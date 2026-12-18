unsafe def unsafePerformIO {τ} [Inhabited τ] (io : IO τ) : τ :=
  match unsafeIO io with
    | Except.ok    a => a
    | Except.error e => panic! s!"unsafePerformIO was a not great idea after all: {e}"

-- Opaque, so proofs can't see a placeholder body that the IO's real result would contradict.
-- Compiled code still runs the IO.
@[implemented_by unsafePerformIO]
opaque totallySafePerformIO {τ} [Inhabited τ] (io : IO τ) : τ
