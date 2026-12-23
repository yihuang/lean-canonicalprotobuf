/-
  Native smoke test for the ByteArray fast paths.

  Built as a `lean_exe` and run with `LEAN_ABORT_ON_NONLINEAR=1`; this
  exercises the generated C code of the `@[csimp]` encoder/decoder and makes
  any nonlinear use / copy of the `markLinear` output buffer panic.
-/
import CanonicalProtobuf

open CanonicalProto

private def packedSchema : CanonicalSchema :=
  ⟨[(1, .repeated (.scalar .uint32)), (2, .scalar .string)], by decide⟩

private def innerSchema : Schema :=
  [(1, .scalar .string), (2, .scalar .int32)]

private def nestedSchema : CanonicalSchema :=
  ⟨[(1, .message innerSchema), (2, .scalar .string), (3, .optional .bool)], by decide⟩

private def packedMsg (n : Nat) : Msg :=
  [(1, .repeated (List.range (n + 1) |>.map (fun i => SVal.n ((i % 100) + 1)))),
   (2, .scalar (.s (bytes [65, 66, 67])))]

private def nestedMsg (n : Nat) : Msg :=
  [(1, .message [(1, .scalar (.s (bytes [120, 121]))), (2, .scalar (.n ((n % 99) + 1)))]),
   (2, .scalar (.s (bytes [104, 105]))),
   (3, .scalar (.n (n % 2)))]

private partial def encodeDecodeLoop (schema : CanonicalSchema) (mk : Nat → Msg) :
    Nat → Bool
  | 0 => true
  | i + 1 =>
      let b := encodeMsg schema (mk i)
      if b.size == 0 then false
      else if (decodeBodyCanon schema b).isNone then false
      else encodeDecodeLoop schema mk i

def main : IO Unit := do
  unless encodeDecodeLoop packedSchema packedMsg 100 do
    throw (IO.userError "packed encode/decode linearity check failed")
  unless encodeDecodeLoop nestedSchema nestedMsg 100 do
    throw (IO.userError "nested encode/decode linearity check failed")
  IO.println "ok: native ByteArray linearity check"
