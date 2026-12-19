(*  Title:  library/show_term_bindings.ML
    Author: Qiyuan Xu (with AI assistance)

Printing with the term bindings of the context folded: below this file, a printed term shows
a subterm equal to the term that the context binds to ?x (by let or an is pattern) as ?x.
On by default; [[show_term_bindings = false]] or Config.put turns it off.

Never folded: automatic names (?thesis, ?this, ..., ?case, and those of declare_automatic);
internal names; names bound by a rule case of the context; a body that is a single constant
or variable, or headed by one of its own lambda-bound variables (%g. g x); a binding with
hidden polymorphism (let ?n = "length []"); a body that is the whole printed term; a name the
printed term uses as a schematic variable of its own (checked per printed term: a goal display
prints each subgoal alone).  Nothing folds with show_question_marks false or in abbreviation mode.

A package that binds names of its own declares them automatic, each for every index, with
declare_automatic: fixed names in a setup, others in the context where it binds them.

Text with a folded ?x means the same only in a context that binds ?x, and Syntax.uncheck_terms
returns ?x likewise.  A tool that carries printed text elsewhere, or analyses unchecked terms,
puts the option to false on its context or prints in a context without the bindings.
*)

signature SHOW_TERM_BINDINGS =
sig
  val show_term_bindings: bool Config.T
  val declare_automatic: string -> Context.generic -> Context.generic
  val contract_term_bindings: Proof.context -> term -> term
end;

structure Show_Term_Bindings: SHOW_TERM_BINDINGS =
struct

val show_term_bindings = Attrib.setup_config_bool \<^binding>\<open>show_term_bindings\<close> (K true);


(* automatic names: Isabelle's, and those a package declares where it binds them *)

structure Automatic = Generic_Data
(
  type T = Symset.T;
  val empty =
    Symset.make
      [Auto_Bind.thesisN, Auto_Bind.thisN, Auto_Bind.dddot_name, Rule_Cases.case_conclN];
  val merge = Symset.merge;
);

val declare_automatic = Automatic.map o Symset.insert;


(* the bindings that may fold *)

fun candidates ctxt =
  let
    val automatic = Automatic.get (Context.Proof ctxt);
    val named =
      Vartab.fold (fn b as ((x, _), _) =>
        not (Symset.member automatic x orelse Name.is_internal x) ? cons b)
        (Variable.binds_of ctxt) [];
  in
    if null named then []
    else
      let
        val cased =
          Proof_Context.dest_cases NONE ctxt
          |> maps (fn (_, Rule_Cases.Case {binds, ...}) => map #1 binds);
      in filter_out (member (op =) cased o #1) named end
  end;


(* rules, as Consts.rev_abbrev *)

fun strip_abss (t as Abs (x, T, b)) =
      if Term.is_dependent b then strip_abss b |>> cons (x, T) else ([], t)
  | strip_abss t = ([], t);

fun rule (xi as (_, i), (T, t)) =
  let
    val (xs, body) = strip_abss (Envir.beta_eta_contract t);
    val vars = map (fn (y, U) => Var ((y, i + 1), U)) (Term.variant_bounds body xs);
    val pat = Term.subst_bounds (rev vars, body);
    val head = Term.head_of pat;
  in
    if is_Var head orelse is_Const pat orelse is_Free pat then NONE
    else SOME (head, (pat, Term.list_comb (Var (xi, T), vars)))
  end;

fun same_head (Const (c, _)) (Const (d, _)) = c = d
  | same_head (Free (x, _)) (Free (y, _)) = x = y
  | same_head (Abs _) _ = true
  | same_head _ _ = false;


(* contraction *)

fun contract_term_bindings ctxt tm =
  let
    val off =
      not (Config.get ctxt show_term_bindings) orelse
      not (Config.get ctxt Printer.show_question_marks) orelse
      Proof_Context.abbrev_mode ctxt;
    val bindings = if off then [] else candidates ctxt;
  in
    if null bindings orelse not (can Term.type_of tm) then tm
    else
      let
        val vars = Term.add_var_names tm [];
        val whole = map Envir.beta_eta_contract [tm, Object_Logic.drop_judgment ctxt tm];
        val rules =
          bindings
          |> filter_out (fn (xi, (_, t)) =>
              member (op =) vars xi orelse member (op aconv) whole (Envir.beta_eta_contract t))
          |> map_filter rule
          |> sort (rev_order o int_ord o apply2 (size_of_term o #1 o #2));
      in
        if null rules then tm
        else
          let
            val thy = Proof_Context.theory_of ctxt;
            fun fold_binding t =
              let val h = Term.head_of t in
                get_first (fn (h', r) =>
                  if same_head h' h then Option.map #1 (Pattern.match_rew thy t r) else NONE) rules
              end;
            val inst = #1 (Variable.import_inst true [tm] (Variable.declare_names tm ctxt));
          in
            Term_Subst.instantiate inst tm
            |> Pattern.rewrite_term_yoyo thy [] [fold_binding]
            |> Term_Subst.instantiate_frees (Variable.import_inst_revert inst)
          end
      end
  end;

val _ =
  Theory.setup (Context.theory_map
    (Syntax_Phases.term_uncheck ~1 "term_bindings" (map o contract_term_bindings)));

end;
