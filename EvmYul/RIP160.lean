import EvmYul.Python
import EvmYul.Wheels
import Conform.Wheels

def blobRIP160 (d : String) : String :=
  runPython "EvmYul/EllipticCurvesPy/rip160.py" d

def RIP160 (d : ByteArray) : Except String ByteArray :=
  ByteArray.ofBlob <| blobRIP160 (toHex d)
