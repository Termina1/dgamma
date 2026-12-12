module DGamma.L2R51PreparedStructure

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.L2R35LeafSuffix
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import DGamma.L2R41Root45Health
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51NativeAlignment
import DGamma.L2R51PrefixAlignment
import DGamma.L2R51SupportAtEnd

%default total
%unbound_implicits off

||| The structural fields that really survive on the prepared fixture.
||| Not a ReplayInvariantBundle: no totality or independence field.
public export
record PreparedReplayStructure {0 end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 trace : Transitions (siblingState 0) end) where
  constructor MkPreparedReplayStructure
  0 preparedAligned : AlignedTransitions Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) trace
  0 preparedDiscipline : RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) trace
  0 preparedInitialWellFormed : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (siblingState 0) = True
  0 preparedInitialEmpty : bindings (registry (siblingState 0)) = []
  0 preparedFinalWellFormed : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True
  0 preparedQuiet : quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True
  0 preparedNoFailure : noFailedFibers end = True
  0 preparedProvenance : RegistrationProvenance (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) trace
  0 preparedRanks : RegistryProtocolRanked (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) end
  0 preparedParentRanks : RegistryParentRanksIncrease (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries) end
  0 preparedPrecedence : PrecedenceAcyclic (fst fixtureDictionaries) end
  0 preparedSupportWellFounded : SupportWellFounded (fst fixtureDictionaries) end
  0 preparedSupportMatchesActive : SupportMatchesActive (fst fixtureDictionaries) (snd fixtureDictionaries) end

||| Derive reachability, provenance and ranks along the actual splice,
||| and prove pointwise support/activity and health at the reached cut.
||| The sole frame is its own pre-Child3 full lookup, before any life.
export
0 siblingBranchStructure : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} -> {removed : List Nat} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) removed
    [(4, anchorComponent True), (5, anchorComponent False)] cut) ->
  (lives : SiblingLives cut) ->
  (0 cellsAtCut : (n : Nat) -> lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    @{fst fixtureDictionaries} n (registry cut) = lookupFiber @{fst fixtureDictionaries} n (registry (siblingState 14))) ->
  PreparedReplayStructure (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace route)) lives)
siblingBranchStructure route lives cellsAtCut = case observeSiblingLives lives cellsAtCut of
  (_, _, finalCells) => case root45RegistryChecks (afterFive lives) finalCells of
    (quietProof, noFailure) => MkPreparedReplayStructure aligned licensed Refl Refl
      (monitorAfter45 finalCells) quietProof noFailure provenance ranks parentRanks
      (\selected, cycle => founded selected (asSupport cycle)) founded
      (root45SupportMatchesActive (afterFive lives) finalCells)
  where
    0 protocol : RegistrationProtocol Bool (\key => Unit) Unit String
    protocol = finiteSiblingProtocol [Just True, Just False, Nothing]
    0 tape : Transitions (siblingState 0) (afterFive lives)
    tape = extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace route)) lives
    0 aligned : AlignedTransitions Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) tape
    aligned = alignReleaseWithLives (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
      siblingPrefix alignedSiblingPrefix route (childLife lives) (fourLife lives) (fiveLife lives)
    0 licensed : RegistrationDiscipline protocol (fst fixtureDictionaries) tape
    licensed = siblingExtensionLicensed route lives
    0 provenance : RegistrationProvenance protocol (fst fixtureDictionaries) tape
    provenance = registrationDisciplineProvenance protocol (fst fixtureDictionaries) tape licensed
    0 reached : ReachedFromEmpty Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive lives)
    reached = MkReachedFromEmpty (siblingState 0) tape aligned Refl Refl
    0 ranks : RegistryProtocolRanked protocol (fst fixtureDictionaries) (afterFive lives)
    ranks = reachedRegistryProtocolRanked protocol (fst fixtureDictionaries) (snd fixtureDictionaries) reached provenance
    0 parentRanks : RegistryParentRanksIncrease protocol (fst fixtureDictionaries) (afterFive lives)
    parentRanks = reachedRegistryParentRanksIncrease protocol (fst fixtureDictionaries) (snd fixtureDictionaries) reached provenance
    0 founded : SupportWellFounded (fst fixtureDictionaries) (afterFive lives)
    founded = supportCombinedWellFounded protocol (fst fixtureDictionaries) (afterFive lives) ranks parentRanks
    0 asSupport : {0 lower, upper : Nat} -> PrecedencePath (fst fixtureDictionaries) (afterFive lives) lower upper ->
      SupportPath (fst fixtureDictionaries) (afterFive lives) lower upper
    asSupport (PrecedenceOne edge) = SupportPathOne (SupportPrecedence edge)
    asSupport (PrecedenceMore edge rest) = SupportPathMore (SupportPrecedence edge) (asSupport rest)
