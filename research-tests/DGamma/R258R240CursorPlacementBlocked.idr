module DGamma.R258R240CursorPlacementBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import DGamma.R258RootCursor
import DGamma.R258RootCursorPair
import DGamma.R258R240RootStages
import DGamma.R258CursorPlacementBlocked
import DGamma.R258R240SecondPlacementBlocked
import Decidable.Equality

%default total
%unbound_implicits off

||| Refuse a Done-style placement on the actual produced second cursor.
||| No replacement tape or expanded package is presumed.
public export
0 r258R240CursorPlacementBlocked :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final, support : SystemState name key value world error} -> {order : List name} ->
  (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail)) ->
  Not (CanonicalInputPlacement name key world error value nameEq keyEq support order (r240OriginalWithTail input tail)
    (cursorTrace (rootCursor (afterFinish (r258R240RootStages protocol nameEq keyEq owner actor root component input tail premises empty unique)))))
r258R240CursorPlacementBlocked protocol nameEq keyEq owner actor root component input tail premises empty unique =
  r258CursorPlacementBlocked (r258R240RootStages protocol nameEq keyEq owner actor root component input tail premises empty unique)
    (r258R240SecondPlacementBlocked protocol nameEq keyEq owner actor root component input tail premises empty)
