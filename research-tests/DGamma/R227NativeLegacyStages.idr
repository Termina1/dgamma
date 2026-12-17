module DGamma.R227NativeLegacyStages

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.R225LegacyLayoutProducer
import DGamma.R225LegacyMacroReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native effect/stage support for the exact existing legacy macro chain.
||| A manually assembled macro result need not have this companion.
public export
data NativeLegacyStages :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coords : NameBijection Nat} ->
  LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coords -> Type where
  NativeStagesDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {order : List name} -> {initial, finalState : SystemState name key value world error} ->
    (0 trace : Transitions initial finalState) ->
    NativeLegacyStages (LegacyMacroDone {nameEq} {keyEq} {protocol} {order} trace)
  NativeStagesNext :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
    {before, between, after : List name} -> {swap : AdjacentActorOrderSwap name before between} ->
    {restOrder : CertifiedActorPermutation name between after} ->
    {initial, sourceLast, middleLast, targetLast : SystemState name key value world error} ->
    {source : Transitions initial sourceLast} -> {middle : Transitions initial middleLast} ->
    {target : Transitions initial targetLast} ->
    {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
    {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
    {local, later : NameBijection Nat} ->
    {step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source middle left right local} ->
    {rest : LegacyMacroReplay name key world error value nameEq keyEq protocol restOrder middle target later} ->
    (0 finiteStep : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source middle) ->
    (0 finiteRest : NativeLegacyStages rest) -> NativeLegacyStages (LegacyMacroNext step rest)

||| Fold actual native replay, not reconstructed names or labels. The shared middle trace is literal.
public export
0 nativeLegacyStageFold :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coords : NameBijection Nat} ->
  {run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coords} ->
  (supported : NativeLegacyStages run) ->
  RelationalReplayCorrespondence name key world error value source target
nativeLegacyStageFold (NativeStagesDone trace) = identityRelationalReplayCorrespondence trace
nativeLegacyStageFold (NativeStagesNext first rest) =
  composeRelationalReplayCorrespondence (finiteDerivationReplayCorrespondence first) (nativeLegacyStageFold rest)

||| Attach the actual native derivation to the existing one-edge macro run, indexed by that very run.
export
0 legacySingletonNativeStages :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {swap : AdjacentActorOrderSwap name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coords : NameBijection Nat} ->
  (run : LegacyMacroReplay name key world error value nameEq keyEq protocol (ActorPermutationStep swap ActorPermutationDone) source target coords) ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  NativeLegacyStages run
legacySingletonNativeStages (LegacyMacroNext step (LegacyMacroDone done)) derivation =
  NativeStagesNext derivation (NativeStagesDone done)

||| Return the actual original stage and the exact callback outcome at each arbitrary effect input.
export
0 readNativeLegacyStage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coords : NameBijection Nat} ->
  {run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coords} ->
  (supported : NativeLegacyStages run) ->
  (actor : name) -> (stage : IteratorStage name key world error value actor target) ->
  (origin : IteratorStage name key world error value actor source ** (input : EffectState name key value world) ->
    iteratorStageOutcome stage input = iteratorStageOutcome origin input)
readNativeLegacyStage supported actor stage =
  (replayIteratorStageOrigin (nativeLegacyStageFold supported) actor stage **
    replayIteratorOutcomePreserved (nativeLegacyStageFold supported) actor stage)

||| Run the actual yielded inverse at its own returned state, distinguishing unavailability and failure.
public export
compensateStageObservation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (IteratorStageOutcome name key value world error) -> Maybe (Either error (IteratorContinuation key value world error, Maybe (EffectState name key value world)))
compensateStageObservation Nothing = Nothing
compensateStageObservation (Just (IteratorRaised failure)) = Just (Left failure)
compensateStageObservation (Just (IteratorYielded next undo continuation)) = Just (Right (continuation, undo next))

||| Observe the indexed iterator and execute its actual compensation; this does not assert raw recovery.
public export
runStageWithCompensation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} -> {actor : name} ->
  {trace : Transitions initial finalState} ->
  IteratorStage name key world error value actor trace -> EffectState name key value world -> Maybe (Either error (IteratorContinuation key value world error, Maybe (EffectState name key value world)))
runStageWithCompensation stage input = compensateStageObservation (iteratorStageOutcome stage input)

||| Compare actual inverse execution, not just continuation shape or identity of names.
export
0 readNativeLegacyCompensation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coords : NameBijection Nat} ->
  {run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coords} ->
  (supported : NativeLegacyStages run) ->
  (actor : name) -> (stage : IteratorStage name key world error value actor target) ->
  (origin : IteratorStage name key world error value actor source ** (input : EffectState name key value world) ->
    (iteratorStageOutcome stage input = iteratorStageOutcome origin input,
     runStageWithCompensation stage input = runStageWithCompensation origin input))
readNativeLegacyCompensation supported actor stage =
  case readNativeLegacyStage supported actor stage of
    (origin ** exactly) => (origin ** \input => (exactly input, cong compensateStageObservation (exactly input)))

||| The old operational consumer order: read the actual tail origin before reading the native head.
export
0 nativeLegacyNodeStageOriginExact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, between, after : List name} -> {swap : AdjacentActorOrderSwap name before between} ->
  {restOrder : CertifiedActorPermutation name between after} ->
  {initial, sourceLast, middleLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {middle : Transitions initial middleLast} ->
  {target : Transitions initial targetLast} ->
  {left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorLeft swap) source} ->
  {right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq (actorRight swap) source} ->
  {local, later : NameBijection Nat} ->
  (step : LegacyCursorLayoutResult name key world error value nameEq keyEq protocol swap source middle left right local) ->
  {rest : LegacyMacroReplay name key world error value nameEq keyEq protocol restOrder middle target later} ->
  (first : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source middle) ->
  (laterStages : NativeLegacyStages rest) ->
  (actor : name) -> (stage : IteratorStage name key world error value actor target) ->
  replayIteratorStageOrigin (nativeLegacyStageFold (NativeStagesNext {step} first laterStages)) actor stage =
    replayIteratorStageOrigin (finiteDerivationReplayCorrespondence first) actor
      (replayIteratorStageOrigin (nativeLegacyStageFold laterStages) actor stage)
nativeLegacyNodeStageOriginExact step first laterStages actor stage = Refl

||| The actual source generator is semantically related at arbitrary related effect inputs, in the same name vocabulary.
export
0 readNativeLegacyGenerator :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {before, after : List name} -> {order : CertifiedActorPermutation name before after} ->
  {initial, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions initial sourceLast} -> {target : Transitions initial targetLast} ->
  {coords : NameBijection Nat} ->
  {run : LegacyMacroReplay name key world error value nameEq keyEq protocol order source target coords} ->
  (supported : NativeLegacyStages run) ->
  (observedKeyEq : DecEq key) -> (actor : name) -> (generator : TraceEffectGenerator name key world error value actor target) ->
  (original : TraceEffectGenerator name key world error value actor source ** PartialMapsRelated (EffectStateEquivalence observedKeyEq)
    (traceGeneratorMap original) (traceGeneratorMap generator))
readNativeLegacyGenerator supported observedKeyEq actor generator =
  (replayGeneratorOrigin (nativeLegacyStageFold supported) actor generator **
    replayGeneratorMapsRelated (nativeLegacyStageFold supported) observedKeyEq actor generator)
