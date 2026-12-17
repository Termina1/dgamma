module DGamma.R258R240ReachedHeadGuard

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
import DGamma.R258ReachedHeadGuard
import Decidable.Equality

%default total
%unbound_implicits off

||| Consumer boundary before a possible expanded package: a block must
||| already be physically located on the actual R240 reached cursor. Only
||| that block's matching attached head is certified; no block is assumed
||| to have survived the move or to exist at the old core cut.
public export
0 r258R240ReachedHeadGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  {final : SystemState name key value world error} -> (tail : Transitions (sourceFinished input) final) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input tail)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq (r240OriginalWithTail input tail)) ->
  {observedOwner : name} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq observedOwner
    (cursorTrace (rootCursor (afterFinish (r258R240RootStages protocol nameEq keyEq owner actor root component input tail premises empty unique)))) ->
  Maybe (AttachedBundleOccurrence name key world error value nameEq keyEq
    (cursorTrace (rootCursor (afterFinish (r258R240RootStages protocol nameEq keyEq owner actor root component input tail premises empty unique))))
    (OInsert root Root component) (S (S (transitionCount (r239Front input)))))
r258R240ReachedHeadGuard protocol nameEq keyEq owner actor root component input tail premises empty unique block =
  r258ReachedHeadGuard (afterFinish (r258R240RootStages protocol nameEq keyEq owner actor root component input tail premises empty unique)) block
