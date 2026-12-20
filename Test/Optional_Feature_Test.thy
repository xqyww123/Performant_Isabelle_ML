(* Run on both stock and patched Isabelle. A visible ML value is not an export. *)
theory Optional_Feature_Test
  imports Performant_Isabelle_ML.Performant_Isabelle_ML
begin

ML \<open>
structure Optional_Example =
struct
  fun inc (n: int) = n + 1;
  val pair = (42, true);
end;
type count' = int;
type ** = int;
datatype collision = unavailable;
\<close>

ML \<open>
structure Optional_Client =
struct
  val inc: theory -> (int -> int) option =
    @{optional_feature Optional_Example.inc :: \<open>count' (* 'a *) -> int\<close>};
  val pair: theory -> (int * bool) option =
    @{optional_feature Optional_Example.pair :: \<open>int * bool\<close>};
  val missing: theory -> (int -> int) option =
    @{optional_feature Missing.value :: \<open>** -> **\<close>};
end;
\<close>

ML \<open>
val _ =
  let
    val thy = \<^theory>;
    fun reject expected request =
      let
        val msg =
          (Context.setmp_generic_context (SOME (Context.Theory thy))
            (ML_Context.eval_source ML_Compiler.flags)
            (Input.string ("val _ = @{optional_feature " ^ request ^ "}")); "")
          handle ERROR message => message;
      in \<^assert> (String.isSubstring expected msg) end;
  in
    \<^assert> (is_none (Optional_Client.inc thy));
    \<^assert> (is_none (Optional_Client.pair thy));
    \<^assert> (is_none (Optional_Client.missing thy));
    reject "qualified feature name" "Unqualified :: int";
    reject "closed ML type" "Optional_Example.inc :: \"'a -> 'a\"";
    reject "closed ML type" "Optional_Example.inc :: \"''a -> int\"";
    reject "Unknown_Optional_Type" "Missing.value :: \"Unknown_Optional_Type.t\""
  end;
\<close>

end
