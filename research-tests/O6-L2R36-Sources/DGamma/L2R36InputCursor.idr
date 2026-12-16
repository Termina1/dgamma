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

||| At the right boundary of the cursor, append exactly the edges that
||| checked each supplied lifecycle continuation. The constructible
||| external input witness is accumulated at this natural association.
public export
0 extendInputCursorByLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, leftCut, rightCut, leftEnd, rightEnd : SystemState name key value world error} ->
  (prior : CheckedInputCursor ne start leftCut rightCut) ->
  (leftLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster leftCut leftEnd) ->
  (rightLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster rightCut rightEnd) ->
  CheckedInputCursor ne start leftEnd rightEnd
extendInputCursorByLife ne ke prior leftLife rightLife = MkCheckedInputCursor
  (appendTransitions (leftInputTrace prior) (leafLifeTrace ne ke leftLife))
  (appendTransitions (rightInputTrace prior) (leafLifeTrace ne ke rightLife))
  (sameExternalAppendSpike ne (atSameInputs prior) (leafInputsInternal ne ke leftLife rightLife))

||| Indices for consumers that already know the two exact physical
||| spines. The cursor still carries the actual trace values, with the
||| erased equalities tying those values to its public positions.
public export
record ExactInputCursor {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) {0 start, leftEnd, rightEnd : SystemState name key value world error}
  (0 expectedLeft : Transitions start leftEnd) (0 expectedRight : Transitions start rightEnd) where
  constructor MkExactInputCursor
  inputCursor : CheckedInputCursor ne start leftEnd rightEnd
  0 exactInputLeft : leftInputTrace inputCursor = expectedLeft
  0 exactInputRight : rightInputTrace inputCursor = expectedRight

||| Pin the actual returned braid's precise two path values before
||| extending either of the paths. No final relation is a premise.
export
0 exactInputFromBraid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {hops : Nat} ->
  {0 start, leftCut, rightCut : SystemState name key value world error} ->
  (left : Transitions start leftCut) -> (right : Transitions start rightCut) ->
  (0 path : ReleaseBraid {name} {key} {world} {error} {value} ne hops left right) ->
  ExactInputCursor ne left right
exactInputFromBraid ne left right path = MkExactInputCursor
  (inputCursorFromBraid ne left right path) Refl Refl

||| Preserve the abstract prefix indices through the actual native
||| append. Only the displayed append is performed, on each side.
export
0 extendExactInputByLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, leftCut, rightCut, leftEnd, rightEnd : SystemState name key value world error} ->
  {0 left : Transitions start leftCut} -> {0 right : Transitions start rightCut} ->
  (prior : ExactInputCursor ne left right) ->
  (leftLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster leftCut leftEnd) ->
  (rightLife : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster rightCut rightEnd) ->
  ExactInputCursor ne (appendTransitions left (leafLifeTrace ne ke leftLife))
    (appendTransitions right (leafLifeTrace ne ke rightLife))
extendExactInputByLife ne ke prior leftLife rightLife = MkExactInputCursor
  (extendInputCursorByLife ne ke (inputCursor prior) leftLife rightLife)
  (cong (\earlier => appendTransitions earlier (leafLifeTrace ne ke leftLife)) (exactInputLeft prior))
  (cong (\earlier => appendTransitions earlier (leafLifeTrace ne ke rightLife)) (exactInputRight prior))

||| Eliminate the cursor by its physical path indices. Neither this
||| proof nor the cursor's extension needs append reassociation.
export
0 exactCursorSharedInputs : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {0 start, leftEnd, rightEnd : SystemState name key value world error} ->
  {0 left : Transitions start leftEnd} -> {0 right : Transitions start rightEnd} ->
  (cursor : ExactInputCursor ne left right) -> SameExternalOrchestration ne left right
exactCursorSharedInputs {ne} {left} cursor =
  replace {p = SameExternalOrchestration ne left} (exactInputRight cursor)
    (replace {p = \first => SameExternalOrchestration ne first (rightInputTrace (inputCursor cursor))}
      (exactInputLeft cursor) (atSameInputs (inputCursor cursor)))
