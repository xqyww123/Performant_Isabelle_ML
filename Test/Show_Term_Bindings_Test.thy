(* Checks for library/show_term_bindings.ML.

   Run it by hand -- like every other test here, it is deliberately NOT in ROOT.
   Failure is an `error'.

   Each case prints a term in a proof context with term bindings and compares the text,
   in print mode [], with the expected one.  check_prop and check_term go through
   Roundtrip_Syntax, so the text must also read back to the same term in that context;
   check_text compares the text only, for the three cases that Roundtrip_Syntax cannot
   take: a term with a schematic variable of its own, show_question_marks false, and a
   term whose type the text does not determine. *)
theory Show_Term_Bindings_Test
  imports Main "../Performant_Isabelle_ML"
begin

ML \<open>
fun assert msg b = if b then () else error ("FAILED: " ^ msg);

fun mismatch label expected s = label ^ ": expected " ^ quote expected ^ ", printed " ^ quote s;

(*the printed text, and that it reads back*)
fun check_with string_of label ctxt t expected =
  (case Print_Mode.setmp [] (string_of ctxt) t of
    SOME (Roundtrip_Syntax.Plain, s) => assert (mismatch label expected s) (s = expected)
  | SOME (_, s) => error ("FAILED: " ^ label ^ ": printed above the plain level: " ^ quote s)
  | NONE => error ("FAILED: " ^ label ^ ": the text does not read back"));

val check_prop = check_with Roundtrip_Syntax.string_of_prop;
val check_term = check_with Roundtrip_Syntax.string_of_term;

(*plain text in one line, in print mode []*)
fun plain_text pretty x =
  Print_Mode.setmp [] (pretty #> Pretty.string_of_ops (Pretty.pure_output_ops (SOME 1000000))) x;

fun text_of ctxt = plain_text (Syntax.pretty_term (Config.put Printer.show_markup false ctxt));

(*the printed text only*)
fun check_text label ctxt t expected =
  let val s = text_of ctxt t in assert (mismatch label expected s) (s = expected) end;
\<close>


section \<open>let\<close>

setup \<open>Context.theory_map (Show_Term_Bindings.declare_automatic "auto")\<close>

notepad
begin
  fix f :: "nat \<Rightarrow> nat" and x a b :: nat and c :: bool
  let ?X = "f x"
  ML_val \<open>
    check_prop "a bound x is not the fixed x" \<^context> \<^prop>\<open>\<forall>x. f x = 0\<close> "\<forall>x. f x = 0";
    check_prop "folding" \<^context> \<^prop>\<open>f x = 0 \<and> (\<forall>y. f x = y)\<close> "?X = 0 \<and> (\<forall>y. ?X = y)";
    check_text "the term's own ?X" \<^context>
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (Var (("X", 0), \<^typ>\<open>nat\<close>), \<^term>\<open>f x\<close>)))
      "?X = f x";
    check_text "the term's own ?Y" \<^context>
      (HOLogic.mk_Trueprop (HOLogic.mk_eq (Var (("Y", 0), \<^typ>\<open>nat\<close>), \<^term>\<open>f x\<close>)))
      "?Y = ?X";
    check_text "show_question_marks false"
      (Config.put show_question_marks false \<^context>) \<^prop>\<open>f x = 0\<close> "f x = 0";
    check_term "the whole term" \<^context> \<^term>\<open>f x\<close> "f x";
  \<close>

  let ?X = "f a"
  ML_val \<open>check_prop "bound again" \<^context> \<^prop>\<open>f x = f a\<close> "f x = ?X"\<close>

  let ?a = "f x" and ?b = "Suc (f x)"
  ML_val \<open>
    check_prop "the outer binding wins" \<^context> \<^prop>\<open>Suc (f x) = f x + f x\<close> "?b = ?a + ?a";
    let val s = plain_text (Pretty.chunks o Proof_Context.pretty_term_bindings) \<^context>
    in assert ("print_term_bindings: " ^ quote s) (String.isSubstring "?b \<equiv> Suc (f x)" s) end;
  \<close>

  let ?S = "{y. f y = x}"
  ML_val \<open>check_prop "a body with a binder" \<^context> \<^prop>\<open>card {z. f z = x} = 0\<close> "card ?S = 0"\<close>

  let ?s = "\<lambda>z. [z]"
  ML_val \<open>
    check_term "polymorphic" \<^context> \<^term>\<open>([x] @ [x], [True])\<close> "(?s x @ ?s x, ?s True)";
    check_term "show_types" (Config.put show_types true \<^context>) \<^term>\<open>[True]\<close>
      "(?s::bool \<Rightarrow> bool list) True";
  \<close>

  let ?h = "\<lambda>g. g x + 1"
  ML_val \<open>
    check_prop "not a higher-order pattern" \<^context> \<^prop>\<open>f x + 1 = 0 \<and> Suc x + 1 = 0\<close>
      "?h f = 0 \<and> ?h Suc = 0"
  \<close>

  let ?F = "\<lambda>y. f y"
  ML_val \<open>check_prop "eta to a free variable" \<^context> \<^prop>\<open>f 3 = 0\<close> "f 3 = 0"\<close>

  let ?N = "a \<noteq> b"
  ML_val \<open>check_prop "before abbreviations" \<^context> \<^prop>\<open>a \<noteq> b \<and> c\<close> "?N \<and> c"\<close>

  let ?n = "length []"
  ML_val \<open>check_text "hidden polymorphism" \<^context> \<^prop>\<open>length ([] :: nat list) = 0\<close> "length [] = 0"\<close>

  let ?auto = "f b"
  ML_val \<open>check_prop "declared automatic" \<^context> \<^prop>\<open>f b = 0\<close> "f b = 0"\<close>

  let ?local = "f (Suc b)"
  ML_prf \<open>Context.>> (Show_Term_Bindings.declare_automatic "local")\<close>
  ML_val \<open>check_prop "declared automatic in the proof" \<^context> \<^prop>\<open>f (Suc b) = 0\<close> "f (Suc b) = 0"\<close>

  note [[show_term_bindings = false]]
  ML_val \<open>check_prop "the option off" \<^context> \<^prop>\<open>f x = 0\<close> "f x = 0"\<close>
end

context notes [[show_term_bindings = false]]
begin

notepad
begin
  fix f :: "nat \<Rightarrow> nat" and x :: nat
  let ?X = "f x"
  ML_val \<open>check_prop "the option off for a context" \<^context> \<^prop>\<open>f x = 0\<close> "f x = 0"\<close>
end

end


section \<open>is patterns\<close>

lemma
  fixes a b :: nat shows "a + b = b + a" (is "?L = ?R")
proof -
  ML_val \<open>check_prop "is" \<^context> \<^prop>\<open>a + b = b + a\<close> "?L = ?R"\<close>
  show ?thesis by simp
qed

lemma
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> nat" shows "f a b = f b a \<Longrightarrow> f b a = f a b" (is "?Q a b \<Longrightarrow> _")
proof -
  ML_val \<open>
    check_prop "a dummy" \<^context> \<^prop>\<open>f a b = f b a \<Longrightarrow> f b a = f a b\<close> "?Q a b \<Longrightarrow> ?Q b a"
  \<close>
  assume "f a b = f b a"
  then show "f b a = f a b" by (rule sym)
qed

lemma
  fixes f :: "nat \<Rightarrow> nat" assumes that: "f x = 0" shows "f x = 0" (is ?P)
proof -
  ML_val \<open>check_prop "a whole statement" \<^context> \<^prop>\<open>f x = 0\<close> "f x = 0"\<close>
  show ?thesis by (fact that)
qed

lemma
  fixes f :: "nat \<Rightarrow> nat" shows "f x = 0 \<Longrightarrow> f x = 0" (is "PROP ?P")
proof -
  ML_val \<open>check_prop "a whole proposition" \<^context> \<^prop>\<open>f x = 0 \<Longrightarrow> f x = 0\<close> "f x = 0 \<Longrightarrow> f x = 0"\<close>
  assume "f x = 0"
  then show "f x = 0" .
qed

lemma
  fixes n :: nat shows "(\<Sum>i\<le>n. 2 * i) = n * (n + 1)" (is "?P n")
proof (induct n)
  ML_val \<open>
    check_prop "the step goal" \<^context>
      \<^prop>\<open>\<And>n. (\<Sum>i\<le>n. 2 * i) = n * (n + 1) \<Longrightarrow> (\<Sum>i\<le>Suc n. 2 * i) = Suc n * (Suc n + 1)\<close>
      "\<And>n. ?P n \<Longrightarrow> ?P (Suc n)"
  \<close>
  case 0
  show ?case by simp
next
  case (Suc n)
  ML_val \<open>
    check_prop "an instance" \<^context> \<^prop>\<open>(\<Sum>i\<le>Suc n. 2 * i) = Suc n * (Suc n + 1)\<close> "?P (Suc n)"
  \<close>
  then show ?case by simp
qed

notepad
begin
  fix f :: "nat \<Rightarrow> nat" and x :: nat
  assume "\<exists>y. f y = x"
  then obtain y where "f y = x" (is "?F = _") by blast
  ML_val \<open>check_prop "obtain" \<^context> \<^prop>\<open>f y = 0\<close> "?F = 0"\<close>
end


section \<open>Names bound by rule cases\<close>

codatatype (discs_sels) 'a ll = lnull: LNil | LCons (lhd: 'a) (ltl: "'a ll")

lemma
  fixes R :: "'a ll \<Rightarrow> 'a ll \<Rightarrow> bool"
  assumes "R xs ys"
  shows "xs = ys"
  using assms
proof (coinduction arbitrary: xs ys rule: ll.coinduct)
  case (Eq_ll xs ys)
  ML_val \<open>
    val binds = Variable.binds_of \<^context>;
    val _ = assert "the case binds lnull" (Vartab.defined binds ("lnull", 0));
    val s = text_of \<^context> \<^prop>\<open>?case\<close>;
    val _ = assert ("a codatatype case: " ^ quote s) (not (String.isSubstring "?" s));
    val _ = \<^prop>\<open>?lnull\<close>;
  \<close>
  oops

coinductive cp :: "nat \<Rightarrow> bool" where "cp n \<Longrightarrow> cp (Suc n)" | "cp 0"

lemma "n = 0 \<Longrightarrow> cp n"
proof (coinduction arbitrary: n)
  case cp
  ML_val \<open>
    val binds = Variable.binds_of \<^context>;
    val _ = assert "the case binds the empty name" (Vartab.defined binds ("", 0));
    val s = text_of \<^context> \<^prop>\<open>?case\<close>;
    val _ = assert ("unnamed introduction rules: " ^ quote s) (not (String.isSubstring "?" s));
  \<close>
  oops

end
