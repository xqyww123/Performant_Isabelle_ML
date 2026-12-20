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
    val result = ML_Syntax.atomic (" " ^ ty ^ " ") ^ " option";
  in
    ML_Antiquotation.value_decl (ML_Context.struct_name ctxt ^ "_unavailable")
      ("(fn (_: theory) => (NONE : " ^ result ^ "))") ctxt
  end;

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
