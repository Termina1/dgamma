module DGamma.L2R36InputCursor

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R30ReleaseBraid
import DGamma.L2R35LeafSuffix
import DGamma.L2R35LeafInputs
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Prefix values and their external witness travel together. The state
||| indices are the actual cuts; extending this cursor does not compare
||| an itinerary by word equality or choose a replacement execution.
public export
record CheckedInputCursor {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (0 origin, leftCut, rightCut : SystemState name key value world error) where
  constructor MkCheckedInputCursor
  leftInputTrace : Transitions origin leftCut
  rightInputTrace : Transitions origin rightCut
  0 atSameInputs : SameExternalOrchestration ne leftInputTrace rightInputTrace

||| Initialize the cursor from the braid that was actually returned, not
||| from a final input-agreement premise.
public export
0 inputCursorFromBraid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {hops : Nat} ->
  {0 start, leftCut, rightCut : SystemState name key value world error} ->
  (left : Transitions start leftCut) -> (right : Transitions start rightCut) ->
  (0 path : ReleaseBraid {name} {key} {world} {error} {value} ne hops left right) ->
  CheckedInputCursor ne start leftCut rightCut
inputCursorFromBraid ne left right path = MkCheckedInputCursor left right (braidExternal ne path)
