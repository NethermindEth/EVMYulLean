import EvmYul.PerformIO

-- Passes the input over stdin, since Linux caps one argument at 128 KiB, and a
-- precompile's input in hex can pass that.
def runPython (script input : String) : String :=
  totallySafePerformIO <| IO.Process.run { cmd := "python3", args := #[script] } (some input)
