module DGamma.L2R59ReplayLifeAfterRelease

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings

import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R35LeafSuffix
import DGamma.L2R35LeafInputs

%default total
%unbound_implicits off

||| A witnessed native base move extends by REPLAYING the old lifecycle
||| suffix, not by accepting a target suffix as a premise. The reached
||| tape has the same literal external inputs and the same runtime snapshot.
||| This does not claim a new primitive adjacent swap or Definition 60.
export
0 replayLifeAfterRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 first, oldCut, newCut, oldEnd : SystemState name key value world error} ->
  (before : Transitions first oldCut) -> (after : Transitions first newCut) ->
  (0 literal : SameExternalOrchestration ne before after) ->
  (0 baseEndpoint : runtimeSnapshot oldCut = runtimeSnapshot newCut) ->
  (0 valid : registryWellFormed @{ne} @{ke} newCut = True) ->
  (oldLife : EmptyLeafLife ne ke roster oldCut oldEnd) ->
  (reached : EmptyLeafReplay ne ke roster newCut oldEnd **
    SameExternalOrchestration ne
      (appendTransitions before (leafLifeTrace ne ke oldLife))
      (appendTransitions after (leafLifeTrace ne ke (checkedLeafReplay reached))))
replayLifeAfterRelease ne ke {roster} {newCut} {oldEnd} before after literal baseEndpoint valid oldLife =
  assemble (replayEmptyLeafLife ne ke oldLife newCut baseEndpoint valid)
  where
    0 assemble : (reached : EmptyLeafReplay ne ke roster newCut oldEnd) ->
      (same : EmptyLeafReplay ne ke roster newCut oldEnd ** SameExternalOrchestration ne
        (appendTransitions before (leafLifeTrace ne ke oldLife))
        (appendTransitions after (leafLifeTrace ne ke (checkedLeafReplay same))))
    assemble reached = (reached ** sameExternalAppendSpike ne literal
      (leafInputsInternal ne ke oldLife (checkedLeafReplay reached)))
