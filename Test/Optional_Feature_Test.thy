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

(*Keep the lookup live, but not the temporary proof context that expanded it.*)
ML \<open>
structure Optional_Lifetime =
struct
  structure Marker = Proof_Data
  (
    type T = int Unsynchronized.ref option;
    fun init _ = NONE;
  );

  val weak = Unsynchronized.ref (NONE: int Unsynchronized.weak_ref option);
  fun mark ctxt =
    let
      val r = Unsynchronized.ref 42;
      val _ = weak := SOME (Weak.weak (SOME r));
    in (K ("", "()"), Marker.put (SOME r) ctxt) end;

  val _ = Theory.setup (ML_Antiquotation.declaration \<^binding>\<open>mark_optional\<close>
    (Scan.succeed ()) (fn _ => fn () => mark));

  fun test debug =
    let
      val flags: ML_Compiler.flags =
       {environment = ML_Env.Isabelle, redirect = false, verbose = false,
        catch_all = false, debug = SOME debug, writeln = writeln, warning = warning};
      fun eval text = ML_Context.eval_source flags (Input.string text);
      fun live () =
        (ML_Heap.full_gc (); ML_Heap.full_gc (); Unsynchronized.weak_active (the (!weak)));
      val _ = eval "val _ = @{mark_optional}; val keep = @{context}";
      val _ = \<^assert> (live ());
      val _ = eval "structure Client = struct val _ = @{mark_optional} \
        \val get = @{optional_feature Missing.inc :: \"int -> int\"} end";
      val _ = \<^assert> (not (live ()));
    in eval "val _ = @{assert} (is_none (Client.get (Context.the_global_context ())))" end;

  val _ = List.app (fn debug =>
    Context.setmp_generic_context (Context.get_generic_context ()) test debug) [false, true];
end;
\<close>

ML \<open>
val bridge_inject = 11;
val bridge_value = 12;
infix bridge_inject bridge_value;
datatype mode = NONE | AUTO;
\<close>

ML \<open>
structure Shadow =
struct
  structure Position = struct end;
  structure Library = Symtab;
  structure Option = Symtab;
  val inc = @{optional_feature Optional_Example.inc :: \<open>int -> int\<close>};
  val pair = @{optional_feature Optional_Example.pair :: \<open>int * bool\<close>};
end;
val _ = \<^assert> (is_none (Shadow.inc (Context.the_global_context ())));
val _ = \<^assert> (is_none (Shadow.pair (Context.the_global_context ())));
\<close>

(*The same client must connect on a patched installation after registration.*)
ML \<open>
val _ =
  if is_some (#lookupStruct ML_Env.name_space "Dynamic_Dispatcher") then
    let
      val thy = \<^theory> |> Context.theory_map (ML_Context.exec (fn () =>
        ML_Context.eval_source ML_Compiler.flags
          (Input.string "val _ = Theory.setup @{provide_feature Optional_Example.inc}")));
    in
      \<^assert> (the (Optional_Client.inc thy) 41 = 42);
      \<^assert> (the (Shadow.inc thy) 41 = 42);
      \<^assert> (is_none (Shadow.pair thy));
      \<^assert> (is_none (Shadow.inc \<^theory>))
    end
  else ();
\<close>

ML \<open>
val _ = \<^assert> ((op bridge_inject, op bridge_value) = (11, 12));
nonfix bridge_inject bridge_value;
\<close>

end
