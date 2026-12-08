module DGamma.L2R32ForcedPrefixExercise

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R8NativeWords
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R32PrefixPhase
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine forced (not quiet) source prefix: Root4 was key-forced on the
||| original R27 native tape. Its whole structural phase stays valid when
||| ANY actual native suffix is appended, with no phase input on that suffix.
export
0 registeredForcedRootSurvivesSuffix : {final : SystemState Nat Bool (\key => Unit) Unit String} ->
  (extra : Transitions (registeredState 12) final) ->
  ForcedRootPhase Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendAvailability registeredTrail (nativeTrailOfChain extra)) (MkRootCatalogEntry 10 4 (anchorComponent True))
registeredForcedRootSurvivesSuffix extra = case registeredSelected of
  (member, forced, _) => appendAuthenticPrefixPhase (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail
    (nativeTrailOfChain extra) (appendAvailability registeredTrail (nativeTrailOfChain extra))
    (MkRootCatalogEntry 10 4 (anchorComponent True)) member (registeredPhases (MkRootCatalogEntry 10 4 (anchorComponent True)) member forced)
