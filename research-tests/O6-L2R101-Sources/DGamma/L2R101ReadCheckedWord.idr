module DGamma.L2R101ReadCheckedWord

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R101CheckedWord

%default total
%unbound_implicits off

||| Inspect a native tape without executing any of its stored requests.
export
0 readCheckedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} ->
  (run : Transitions start end) -> CheckedWord run (nativeRequests run)
readCheckedWord NoTransitions = WordEnd
readCheckedWord (MoreTransitions (Fired ne ke action tag checked) tail) =
  WordStep ne ke action tag checked (readCheckedWord tail)
