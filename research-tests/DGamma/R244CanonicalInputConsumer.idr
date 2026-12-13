module DGamma.R244CanonicalInputConsumer

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableCrossTraceSpike
import Decidable.Equality

%default total
%unbound_implicits off

||| Restricted canonical input consumer, not a canonical selector. For
||| an actual reached cursor and a canonical schedule indexed by that
||| very reached trace, preserve the original root-input occurrences and
||| their executable word. No operational permutation or right history.
public export
0 r244CanonicalInputConsumer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, sourceFinal : SystemState name key value world error} ->
  (source : Transitions first sourceFinal) ->
  (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (schedule : CanonicalSchedule name key world error value protocol nameEq keyEq (cursorTrace cursor)) ->
  (SameExternalOrchestration nameEq source (canonicalTrace schedule),
   DPair.fst (nativeStableRootTape nameEq first source) =
   DPair.fst (nativeStableRootTape nameEq first (canonicalTrace schedule)))
r244CanonicalInputConsumer protocol nameEq keyEq {first} source cursor schedule =
  verify (sameExternalOrchestrationTransitiveSpike nameEq
    (o19FiniteSameExternalInputs nameEq (cursorDerivation cursor)) (placementExternalInputsSame (inputPlacement schedule)))
  where
    0 verify : SameExternalOrchestration nameEq source (canonicalTrace schedule) ->
      (SameExternalOrchestration nameEq source (canonicalTrace schedule),
       DPair.fst (nativeStableRootTape nameEq first source) =
       DPair.fst (nativeStableRootTape nameEq first (canonicalTrace schedule)))
    verify external = (external, sameNativeRootWord external
      (DPair.snd (nativeStableRootTape nameEq first source))
      (DPair.snd (nativeStableRootTape nameEq first (canonicalTrace schedule))))
