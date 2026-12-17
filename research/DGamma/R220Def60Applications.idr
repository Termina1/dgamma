module DGamma.R220Def60Applications

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5PrintedDef60
import DGamma.CP5PrintedSimeq
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormInputs
import DGamma.R220OrderFreeInputs
import DGamma.R220OrderFreeNonVacuity
import DGamma.R220PairInputCorrespondence
import DGamma.R220Part1NonVacuity
import DGamma.R220PrintedIndependence
import DGamma.R220PrintedIterator
import DGamma.R220PrintedNonVacuity
import DGamma.R220TrivialAmbientNonVacuity
import DGamma.Section3Example
import DGamma.Unified
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The split-callback laws and both native results inhabit the same pair.
||| The row-only callback laws omit atomic registration; they do not prove
||| Def. 60 for the paper iterators. Phase 1 uses separate native replay.
export
0 licensedPairSplitCallbackLaws :
  (TraceNoAmbientWrites pairAB,
   TraceNoAmbientWrites pairBA,
   PrintedPairwise Nat PairPrintedState PairStage PairComponent
     pairPrintedSimeq exactEquality (PairSeedFamily pairAB) pairSplitStep,
   PrintedPairwise Nat PairPrintedState PairStage PairComponent
     pairPrintedSimeq exactEquality (PairSeedFamily pairBA) pairSplitStep,
   PairCanonicalForm pairInputs licensedPairNormalFormInputs,
   PairPrunedComparison (r213PairCut 18) (fst r220BAPlan)
     (currentNameBijection (endpointRenaming pairInputs)))
licensedPairSplitCallbackLaws =
  (pairABNoAmbientWrites, pairBANoAmbientWrites,
   pairABSplitCallbackIndependent, pairBASplitCallbackIndependent,
   licensedPairCanonicalForm, licensedPairLeafPrunedConfluence)

-- At the shared initial two-root cut, there are no reserved provisions.
public export
pairAtomicProbe : PairPrintedState
pairAtomicProbe = MkPrintedState (registry (r213PairCut 2))
  (projectEffectState @{pairPrintedNameEq} (r213PairCut 2))

public export
pairActualDraw : Nat -> Nat
pairActualDraw 0 = 1
pairActualDraw _ = 5

public export
pairAtomicProbeAfterFour : PairPrintedState
pairAtomicProbeAfterFour = maybe pairAtomicProbe yieldedState
  (pairAtomicStep pairActualDraw 4 ParentIter pairAtomicProbe)

export
0 pairAtomicEachSucceedsAlone :
  ( isJust (pairAtomicStep pairActualDraw 0 ParentIter pairAtomicProbe) = True
  , isJust (pairAtomicStep pairActualDraw 4 ParentIter pairAtomicProbe) = True )
pairAtomicEachSucceedsAlone = (Refl, Refl)

||| After 4 registers the provider at draw 5, its declaration reserves
||| toySpecA. This blocks 0 even if 0 chooses a different fresh draw.
export
0 pairAtomicOtherDrawsBlocked : (candidate : Nat) ->
  pairAtomicStep (const candidate) 0 ParentIter pairAtomicProbeAfterFour = Nothing
pairAtomicOtherDrawsBlocked _ = Refl

0 mixedYieldImpossible :
  {0 ok : PrintedYield PairPrintedState PairStage PairComponent} ->
  PrintedYieldRelated PairPrintedState PairStage PairComponent
    pairPrintedSimeq exactEquality Nothing (Just ok) -> Void
mixedYieldImpossible x impossible

0 differentParents : Not ((the Nat 0) = 4)
differentParents Refl impossible

||| Clause (55) fails already for one foreign forward. The contradiction
||| uses only successful vs absent yield, independent of how successful
||| inverse maps and the two choices of registered names are compared.
export
0 pairAtomicParentsRefute : (family : Nat -> PairStage -> Type) ->
  family 0 ParentIter -> family 4 ParentIter ->
  PrintedPairwise Nat PairPrintedState PairStage PairComponent
    pairPrintedSimeq exactEquality family (pairAtomicStep pairActualDraw) -> Void
pairAtomicParentsRefute family zero four alleged = mixedYieldImpossible
  (printedStable alleged 0 4 differentParents ParentIter ParentIter ParentIter zero four
    PrintedRoot (PrintedForward ParentIter PrintedRoot) pairAtomicProbe)

0 pairABFourParent : PairSeedFamily pairAB 4 ParentIter
pairABFourParent = (InitialParent, (Root ** r213PairCut 0 ** r213PairCut 1 ** _ ** (OccursHere, Refl)))

0 pairABZeroParent : PairSeedFamily pairAB 0 ParentIter
pairABZeroParent = (InitialParent, (Root ** r213PairCut 1 ** r213PairCut 2 ** _ ** (OccursLater OccursHere, Refl)))

0 pairBAFourParent : PairSeedFamily pairBA 4 ParentIter
pairBAFourParent = (InitialParent, (Root ** r213PairCut 0 ** r213PairCut 1 ** _ ** (OccursHere, Refl)))

0 pairBAZeroParent : PairSeedFamily pairBA 0 ParentIter
pairBAZeroParent = (InitialParent, (Root ** r213PairCut 1 ** r213PairCut 2 ** _ ** (OccursLater OccursHere, Refl)))

||| Neither original tape has an atomic Def. 47/60 independence certificate
||| for these iterator seeds. Their native schedules split the callbacks.
export
0 pairAtomicDef60Refuted :
  ( Not (PrintedPairwise Nat PairPrintedState PairStage PairComponent
      pairPrintedSimeq exactEquality (PairSeedFamily pairAB) (pairAtomicStep pairActualDraw))
  , Not (PrintedPairwise Nat PairPrintedState PairStage PairComponent
      pairPrintedSimeq exactEquality (PairSeedFamily pairBA) (pairAtomicStep pairActualDraw)) )
pairAtomicDef60Refuted =
  ( pairAtomicParentsRefute (PairSeedFamily pairAB) pairABZeroParent pairABFourParent
  , pairAtomicParentsRefute (PairSeedFamily pairBA) pairBAZeroParent pairBAFourParent )

0 mixedMapsImpossible : {0 out : PairPrintedState} ->
  PartialRelated PairPrintedState (relation pairPrintedSimeq) (Just out) Nothing -> Void
mixedMapsImpossible x impossible

||| Distinct draws above suffice to refute yield stability. The all-draw
||| interpretation also fails commutation: at the same legal fresh draw 5,
||| 0's captured retirement can run after 4's birth but not before it. This
||| obstruction requires shared draw choices, not a clash of provision keys.
export
0 pairAtomicSharedDrawCommuteRefuted :
  Not (PartialCommute pairPrintedSimeq
    (runPrintedMonoid {step = pairAtomicStep (const 5) 0}
      (PrintedInverse ParentIter PrintedRoot pairAtomicProbe))
    (runPrintedMonoid {step = pairAtomicStep (const 5) 4}
      (PrintedForward ParentIter PrintedRoot)))
pairAtomicSharedDrawCommuteRefuted alleged = mixedMapsImpossible (alleged pairAtomicProbe)

-- A second catalog, with the same two parent names but different tagged
-- children. This isolates name choice from the actual pair's key conflict.
0 disjointChildren :
  ( provisionOverlap @{pairPrintedKeyEq} (componentProvisions providerComponent)
      (componentProvisions consumerComponent) = False
  , provisionOverlap @{pairPrintedKeyEq} (componentProvisions consumerComponent)
      (componentProvisions providerComponent) = False )
disjointChildren = (Refl, Refl)

registerAAtFive : PairStage -> PairPrintedState -> Maybe (PrintedYield PairPrintedState PairStage PairComponent)
registerAAtFive _ = pairAtomicRegister 0 5 providerComponent

registerBAtFive : PairStage -> PairPrintedState -> Maybe (PrintedYield PairPrintedState PairStage PairComponent)
registerBAtFive _ = pairAtomicRegister 4 5 consumerComponent

||| Merely assigning disjoint provisions does not make two registrars
||| independent when the monoids include every legal draw. Both can take
||| the draw 5 alone; the inverse captured by the first is undefined before
||| the second inserts 5, and defined afterwards. A positive two-registrar
||| example cannot infer commutation from disjoint keys alone.
export
0 disjointProvisionsStillShareDraw :
  ( provisionOverlap @{pairPrintedKeyEq} (componentProvisions providerComponent)
      (componentProvisions consumerComponent) = False
  , provisionOverlap @{pairPrintedKeyEq} (componentProvisions consumerComponent)
      (componentProvisions providerComponent) = False
  , Not (PartialCommute pairPrintedSimeq
      (runPrintedMonoid {step = registerAAtFive}
        (PrintedInverse ParentIter PrintedRoot pairAtomicProbe))
      (runPrintedMonoid {step = registerBAtFive}
        (PrintedForward ParentIter PrintedRoot))) )
disjointProvisionsStillShareDraw = case disjointChildren of
  (ab, ba) => (ab, ba, \commute => mixedMapsImpossible (commute pairAtomicProbe))
