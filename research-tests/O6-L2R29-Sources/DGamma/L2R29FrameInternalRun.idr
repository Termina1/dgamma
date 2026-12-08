module DGamma.L2R29FrameInternalRun

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R5Extensional
import DGamma.L2R29ChildSquare
import DGamma.L2R29RootSuffix
import Decidable.Equality

%default total
%unbound_implicits off

||| Link an already derived INTERNAL square and its newly replayed root
||| suffix to one shared physical prefix. `valid` belongs to the square's
||| own actual cut; the suffix's checks and end agreement are conclusions.
export
0 frameInternalSquare : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, source, afterPair, final : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (early, late : Action name key value world error) ->
  (pre : Transitions initial source) -> (pair : Transitions source afterPair) ->
  (tail : Transitions afterPair final) -> RootBirthSuffix ne ke tail ->
  (square : InternalControlSquare name key world error value ne early late pair) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (oppositeEnd square) = True) ->
  (destination : SystemState name key value world error **
    run : Transitions initial destination **
    (SameExternalOrchestration ne (appendTransitions pre (appendTransitions pair tail)) run,
     RegistryExtensional name key world error value ne final destination))
frameInternalSquare ne ke early late pre pair tail rootSuffix square valid =
  case replayRootBirthSuffix ne ke (oppositeEnd square) rootSuffix (squareObservation square) valid of
    MkReplayedRootSuffix end replayed external output =>
      (end ** appendTransitions pre
        (MoreTransitions (oppositeFirst square) (MoreTransitions (oppositeSecond square) replayed)) **
        (sameExternalAppendSpike ne (sameExternalOrchestrationReflexiveSpike ne pre)
          (sameExternalAppendSpike ne (squarePreservesExternal square) external),
         snapshotIntoExtensional ne _ end output))
