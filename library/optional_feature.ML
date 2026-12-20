(*  Title:      Performant_Isabelle_ML/library/optional_feature.ML
    Author:     Performant Isabelle/ML contributors

Optional patch functions for libraries that also run on stock Isabelle.
*)

local

(*Keep the request syntax and type checks of Dynamic_Dispatcher.setup_client.
  Without the dispatcher, even a visible implementation is unavailable.*)
fun unavailable _ ((name, pos), source) ctxt =
  let
    val _ =
      if Long_Name.is_qualified name andalso Long_Name.is_identifier name then ()
      else error ("Expected qualified feature name, found " ^ quote name ^ Position.here pos);
    val (ty, ty_pos) = Input.source_content source;
    val _ =
      if exists (fn tok => ML_Lex.kind_of tok = ML_Lex.Type_Var) (ML_Lex.tokenize ty)
      then error ("Expected closed ML type for dynamic feature " ^ quote name ^
        Position.here ty_pos)
      else ();
    (*Resolve names outside the client, but apply K in the body: a function
      created in the temporary structure can keep its ML_context alive.*)
    val env_name = ML_Context.struct_name ctxt;
    val (a, ctxt1) = ML_Context.variant (env_name ^ "_lookup") ctxt;
    val (k, ctxt2) = ML_Context.variant (env_name ^ "_const") ctxt1;
    val (n, ctxt') = ML_Context.variant (env_name ^ "_none") ctxt2;
    val env =
      "type " ^ a ^ " = Context.theory -> " ^ ML_Syntax.atomic (" " ^ ty ^ " ") ^
        " Option.option;\n" ^
      "val " ^ k ^ " = Library.K;\n" ^
      "val " ^ n ^ " = Option.NONE;\n";
    fun qualify x = env_name ^ "." ^ x;
    val body = ML_Syntax.atomic (qualify k ^ " " ^ qualify n ^ " : " ^ qualify a);
  in (K (env, body), ctxt') end;

in

(*Probe once. A present but incompatible dispatcher is a load error.*)
val _ =
  if is_some (#lookupStruct ML_Env.name_space "Dynamic_Dispatcher") then
    ML_Context.eval_source ML_Compiler.flags
      (Input.string "val _ = Theory.setup \
        \(Dynamic_Dispatcher.setup_client (Binding.name \"optional_feature\"))")
  else
    Theory.setup (ML_Antiquotation.declaration \<^binding>\<open>optional_feature\<close>
      (Scan.lift (Parse.name_position --| Parse.$$$ "::" -- Parse.embedded_input)) unavailable);

end;
