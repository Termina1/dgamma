module DGamma.L2R45Survivor

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.Nat
import Data.Fin
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Anchor
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R44Priority
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun
import DGamma.L2R39ParentStem
import DGamma.L2R35LeafSuffix
import DGamma.L2R35LeafWrites
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35NeutralHistories
import DGamma.L2R35SurvivingBirth
import DGamma.L2R35HistoryBox
import DGamma.L2R36HistorySplice
import DGamma.L2R36SiblingCells
import DGamma.L2R36LeafLookups
import DGamma.L2R36ReachedCells
import DGamma.L2R37LeafValid
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45RouteFrame
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.L2R5Extensional
import DGamma.L2R34Birth
import DGamma.L2R35AdmittedRoute
import DGamma.L2R45CallFacts

%default total
%unbound_implicits off

||| The canonical call's own itinerary, now exposed at the computed
||| concrete word for the R36/R38 dependent consumers.
public export
0 siblingBARoute : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
  [2,1] [(4, anchorComponent True), (5, anchorComponent False)] (canonicalDestination siblingReadySource siblingReturned)
siblingBARoute = DPair.fst returnedNativeBA

||| Child3's source cell really belongs to parent0 and is the neutral,
||| not retired, fresh inactive leaf. This is before both removals.
export
0 neutralChildAtSource : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  @{fst fixtureDictionaries} 3 (registry (siblingState 10)) = Just (freshFiber (siblingProgram []) (ChildOf 0))
neutralChildAtSource = Refl

||| The complete Child3 cell persists through R44's own actual [2,1]
||| removals and real ordered Root4/Root5 insertions. The lookup is not
||| transferred from any historically returned BA trace.
export
0 neutralChildAtReturn : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  @{fst fixtureDictionaries} 3 (registry (canonicalDestination siblingReadySource siblingReturned)) =
  Just (freshFiber (siblingProgram []) (ChildOf 0))
neutralChildAtReturn = trans (releasesAndRootsKeepLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 3
  outsideRemoved outsideRoots siblingBARoute) neutralChildAtSource
  where
    0 outsideRemoved : Not (Elem (the Nat 3) [2,1])
    outsideRemoved Here impossible
    outsideRemoved (There Here) impossible
    outsideRemoved (There (There empty)) = absurd empty
    0 outsideRoots : Not (Elem (the Nat 3) [4,5])
    outsideRoots Here impossible
    outsideRoots (There Here) impossible
    outsideRoots (There (There empty)) = absurd empty

||| Validity follows the actual interpreted Remove/Root route, from its
||| genuine R34 source monitor. It is not inferred from a BA name list.
export
0 siblingReturnedValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (canonicalDestination siblingReadySource siblingReturned) = True
siblingReturnedValid = DGamma.L2R35AdmittedRoute.releaseCheckCut (fst fixtureDictionaries) (snd fixtureDictionaries)
  siblingBARoute (sourceValid siblingReadySource)

||| Evaluate a real Child3 Begin at the canonical endpoint read from
||| the interpreter. Both the entire source cell and monitor were proved.
public export
0 canonicalNeutralOpening : DGamma.CP5RankedEarlyApplicabilitySpike.CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries)
  (canonicalDestination siblingReadySource siblingReturned) (LBegin 3) LBeginTag
canonicalNeutralOpening = DGamma.CP5O19ResolvedOpeningRowSpike.o19BeginAtResolvedState
  (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (canonicalDestination siblingReadySource siblingReturned)
  (siblingProgram []) (ChildOf 0) (fiberTable (freshFiber (siblingProgram []) (ChildOf 0)))
  EmptyView neutralChildAtReturn Refl siblingReturnedValid

||| Finish the empty program on the cut actually reached by Begin3.
public export
0 canonicalNeutralFinish : DGamma.CP5RankedEarlyApplicabilitySpike.CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries)
  (earlyApplicationFinal canonicalNeutralOpening) (LAdvance 3) LFinishTag
canonicalNeutralFinish = DGamma.L2R35EmptyLeafRules.finishEmptyLeafFromOpening (fst fixtureDictionaries) (snd fixtureDictionaries) 3
  (ChildOf 0) (MkCoeffectSpec [] UniqueNil) (canonicalDestination siblingReadySource siblingReturned)
  neutralChildAtReturn canonicalNeutralOpening

||| A singleton checked life on the canonical output, not on the
||| historical deferred sibling state and not just an appended label pair.
public export
0 canonicalNeutralLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3]
  (canonicalDestination siblingReadySource siblingReturned)
  (earlyApplicationFinal canonicalNeutralFinish)
canonicalNeutralLife = LeafLifeThen 3
  (earlyApplicationChecked canonicalNeutralOpening)
  (earlyApplicationChecked canonicalNeutralFinish) LeafLifeDone

||| Pointwise full lookup agreement with the genuine AB root-suffix
||| cut, obtained from the two actual snapshots (not BA proof equality).
export
0 canonicalSiblingCutCells : (n : Nat) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries}
    n (registry (canonicalDestination siblingReadySource siblingReturned)) =
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries}
    n (registry (siblingState 14))
canonicalSiblingCutCells n = sym (extensionalLookup
  (DGamma.L2R5Extensional.snapshotIntoExtensional (fst fixtureDictionaries) (siblingState 14)
    (canonicalDestination siblingReadySource siblingReturned) (observed siblingReturned)) n)
  where
    0 observed : (result : CanonicalReleaseReturn siblingReadySource) ->
      runtimeSnapshot (siblingState 14) = runtimeSnapshot (canonicalDestination siblingReadySource result)
    observed (_ ** native) = snd (normalizedObservations native)

||| The actual Finish grants an active Child3@parent0 and frames every
||| foreign binding; the snapshot comparison is only at its prior cut.
export
0 canonicalFinishedCells : SiblingFinishedCells
  (earlyApplicationFinal canonicalNeutralFinish)
canonicalFinishedCells = observeSiblingFinish (canonicalDestination siblingReadySource siblingReturned)
  (earlyApplicationFinal canonicalNeutralFinish)
  canonicalNeutralLife canonicalSiblingCutCells

||| Expose the original checked AB/Child3 comparison trajectory.
public export
0 originalChildTape : Transitions (siblingState 0)
  (earlyApplicationFinal originalNeutralFinish)
originalChildTape = appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair)

||| Prefix of the new continuation with actual sibling-normalizer roots
||| and the actual observed Child3 Begin/Finish appended once.
public export
0 canonicalChildTape : Transitions (siblingState 0)
  (earlyApplicationFinal canonicalNeutralFinish)
canonicalChildTape = appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace siblingBARoute))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) canonicalNeutralLife)

||| Both original and actual child-appended paths are licensed. Their
||| full generated-registration history is paired at the common prefix;
||| removing siblings 1/2 later is not generation withdrawal.
export
0 canonicalChildHistories : RoutedHistoryBox (finiteSiblingProtocol [Just True, Just False, Nothing])
  (fst fixtureDictionaries) originalChildTape canonicalChildTape
canonicalChildHistories = siblingBoundaryHistories siblingOriginalRoute originalNeutralPair siblingBARoute canonicalNeutralLife

||| Parent0's full active frame also survives on this physical R44
||| branch. The frame comes from its source binding, not a destination
||| lookup or a historically expected BA endpoint.
export
0 parentZeroAtReturn : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  @{fst fixtureDictionaries} 0 (registry (canonicalDestination siblingReadySource siblingReturned)) = Just (siblingFrame 3)
parentZeroAtReturn = trans (releasesAndRootsKeepLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 0
  outsideRemoved outsideRoots siblingBARoute) Refl
  where
    0 outsideRemoved : Not (Elem (the Nat 0) [2,1])
    outsideRemoved Here impossible
    outsideRemoved (There Here) impossible
    outsideRemoved (There (There empty)) = absurd empty
    0 outsideRoots : Not (Elem (the Nat 0) [4,5])
    outsideRoots Here impossible
    outsideRoots (There Here) impossible
    outsideRoots (There (There empty)) = absurd empty
