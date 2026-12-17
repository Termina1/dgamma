module DGamma.L2R27DepartureFrames

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19IndexedCore
import DGamma.L2R23CandidateWord
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27License
import DGamma.L2R27DepartureNative
import DGamma.L2R26BundleControls
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Earlier physical owner core beginning with actual Begin0 and ending
||| in the original A release. Child B is born INSIDE this earlier core.
public export
0 priorAReleaseCore : Transitions (registeredState 1) (registeredState 8)
priorAReleaseCore =
  MoreTransitions (registeredEdge 1)
    (MoreTransitions (registeredEdge 2)
      (MoreTransitions (registeredEdge 3)
        (MoreTransitions (registeredEdge 4)
          (MoreTransitions (registeredEdge 5)
            (MoreTransitions (registeredEdge 6)
              (MoreTransitions (registeredEdge 7)
                NoTransitions))))))

||| The earlier actual attached birth (Root4) is immediately after A.
public export
0 priorABirthBundle : Transitions (registeredState 8) (departureCut 0)
priorABirthBundle = MoreTransitions departureEdge0 NoTransitions

||| Later, entirely separate native departure core after both Retires.
public export
0 childBDepartureCore : Transitions (departureCut 2) (departureCut 5)
childBDepartureCore = MoreTransitions departureEdge3 (MoreTransitions departureEdge4 (MoreTransitions departureEdge5 NoTransitions))

||| Exact native decomposition. The child retirement and parent-root
||| retirement are between the first attached body and the later core.
public export
0 childBDepartureRun : Transitions (registeredState 0) (departureCut 5)
childBDepartureRun = MoreTransitions (registeredEdge 0)
  (appendTransitions (appendTransitions priorAReleaseCore priorABirthBundle)
    (MoreTransitions departureEdge1 (MoreTransitions departureEdge2 childBDepartureCore)))

||| The first segment really has the frozen production owned-core plus
||| attached-birth grammar. This is a local body, not a global open episode
||| claim (the host later departs) or a sanctioned replay theorem.
export
0 priorAttachedBody : ActorLifecycleOnly (fst fixtureDictionaries) 0 (appendTransitions priorAReleaseCore priorABirthBundle)
priorAttachedBody = ActorWithForcedRoots priorAReleaseCore coreOwned priorABirthBundle
  (ForcedBundleInsert 4 (anchorComponent True) departureEdge0 NoTransitions Refl
    (DGamma.CP3.KeyReleased releaseA) ForcedBundleEnd)
  where
    0 throughRetireA : Transitions (registeredState 1) (registeredState 7)
    throughRetireA = MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2)
      (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4)
        (MoreTransitions (registeredEdge 5) (MoreTransitions (registeredEdge 6) NoTransitions)))))
    0 releaseA : DGamma.CP3.AttachedRelease Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 0 priorAReleaseCore (anchorComponent True)
    releaseA = DGamma.CP3.MkAttachedRelease 1 (retireFiber (freshFiber (anchorComponent True) (ChildOf 0)))
      (MkLocatedActionOccurrence (registeredState 7) (registeredState 8) throughRetireA (registeredEdge 7)
        NoTransitions Refl Refl) Refl Refl True Here Here
    0 coreOwned : ActorLifecycleCore (fst fixtureDictionaries) 0 priorAReleaseCore
    coreOwned = CoreLifecycleStep (registeredEdge 1) _ Refl Refl
      (CoreYieldedRegistrationStep (registeredEdge 2) _ Refl
        (CoreLifecycleStep (registeredEdge 3) _ Refl Refl
          (CoreYieldedRegistrationStep (registeredEdge 4) _ Refl
            (CoreLifecycleStep (registeredEdge 5) _ Refl Refl
              (CoreChildRetireStep (registeredEdge 6) _ 1 (freshFiber (anchorComponent True) (ChildOf 0)) Refl Refl Refl
                (CoreChildRemoveStep (registeredEdge 7) NoTransitions 1 (retireFiber (freshFiber (anchorComponent True) (ChildOf 0)))
                  Refl Refl Refl CoreLifecycleEnd))))))

||| A later CP3 actor core, not a root control in the ordered bundle.
||| Its B removal uses the actual source lookup of a child of actor0.
export
0 laterChildBDepartureOwned : ActorLifecycleCore (fst fixtureDictionaries) 0 childBDepartureCore
laterChildBDepartureOwned = CoreLifecycleStep departureEdge3
  (MoreTransitions departureEdge4 (MoreTransitions departureEdge5 NoTransitions)) Refl Refl
  (CoreChildRemoveStep departureEdge4 (MoreTransitions departureEdge5 NoTransitions) 2
    (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl Refl
    (CoreLifecycleStep departureEdge5 NoTransitions Refl Refl CoreLifecycleEnd))

||| Authentic earlier generation in the complete departure branch, with
||| actual program-counter provenance at its genuine birth, not a seeded row.
export
0 earlierBInDeparture :
  (born : LocatedGeneratedRegistration 2 0 (anchorComponent False) childBDepartureRun **
    (registrationOrdinal born = 4,
     ParentRegistrationYield registeredProtocol (fst fixtureDictionaries) 0 (anchorComponent False) (registrationBefore born)))
earlierBInDeparture = (MkLocatedGeneratedRegistration (registeredState 4) (registeredState 5) pre (registeredEdge 4)
  post Refl Refl ** (Refl, snd registeredRequests))
  where
    0 pre : Transitions (registeredState 0) (registeredState 4)
    pre = MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1)
      (MoreTransitions (registeredEdge 2) (MoreTransitions (registeredEdge 3) NoTransitions)))
    0 post : Transitions (registeredState 5) (departureCut 5)
    post = MoreTransitions (registeredEdge 5) (MoreTransitions (registeredEdge 6) (MoreTransitions (registeredEdge 7)
      (MoreTransitions departureEdge0 (MoreTransitions departureEdge1 (MoreTransitions departureEdge2 childBDepartureCore)))))

||| Follow B's *exact* binding, not merely its name: same fresh generation
||| across earlier Finish, controls on A, and the earlier attached root.
||| Its real earlier retirement changes only the status; foreign retirement
||| of parent0 and LLeave do not change it before the later Remove.
export
0 retiredBAtLaterDeparture :
  (lookupFiber @{fst fixtureDictionaries} 2 (registry (departureCut 0)) = Just (freshFiber (anchorComponent False) (ChildOf 0)),
   lookupFiber @{fst fixtureDictionaries} 2 (registry (departureCut 2)) = Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))),
   lookupFiber @{fst fixtureDictionaries} 2 (registry (departureCut 3)) = Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))))
retiredBAtLaterDeparture = (beforeRetire, atLeave,
  followForeignLabel (fst fixtureDictionaries) 2 retiredB departureEdge3 (LLeave 0) Refl apartZero atLeave)
  where
    bornB : Fiber Nat Bool (\key => Unit) Unit String
    bornB = freshFiber (anchorComponent False) (ChildOf 0)
    retiredB : Fiber Nat Bool (\key => Unit) Unit String
    retiredB = retireFiber bornB
    0 apartZero : Not (the Nat 2 = 0)
    apartZero Refl impossible
    0 apartOne : Not (the Nat 2 = 1)
    apartOne Refl impossible
    0 apartFour : Not (the Nat 2 = 4)
    apartFour Refl impossible
    0 beforeRetire : lookupFiber @{fst fixtureDictionaries} 2 (registry (departureCut 0)) = Just bornB
    beforeRetire = followForeignLabel (fst fixtureDictionaries) 2 bornB departureEdge0 (OInsert 4 Root (anchorComponent True)) Refl apartFour
      (followForeignLabel (fst fixtureDictionaries) 2 bornB (registeredEdge 7) (ORemove 1) Refl apartOne
        (followForeignLabel (fst fixtureDictionaries) 2 bornB (registeredEdge 6) (ORetire 1) Refl apartOne
          (followForeignLabel (fst fixtureDictionaries) 2 bornB (registeredEdge 5) (LAdvance 0) Refl apartZero Refl)))
    0 afterRetire : lookupFiber @{fst fixtureDictionaries} 2 (registry (departureCut 1)) = Just retiredB
    afterRetire = lookupReplacedFiber @{fst fixtureDictionaries} 2 bornB retiredB (registry (departureCut 0)) beforeRetire
    0 atLeave : lookupFiber @{fst fixtureDictionaries} 2 (registry (departureCut 2)) = Just retiredB
    atLeave = followForeignLabel (fst fixtureDictionaries) 2 retiredB departureEdge2 (ORetire 0) Refl apartZero afterRetire

||| Physical later control on the complete native branch, with exact
||| retained ChildOf0/[False] declaration, inactive/uninstalled lifecycle
||| and retirement from the earlier genuine generation.
export
0 physicalBDepartureRemoval :
  (actual : LocatedActionOccurrence (ORemove 2) childBDepartureRun **
    (locatedActionOrdinal actual = 12,
     lookupFiber @{fst fixtureDictionaries} 2 (registry (actionBeforeState actual)) =
       Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0)))))
physicalBDepartureRemoval = (MkLocatedActionOccurrence (departureCut 3) (departureCut 4) splitAtRemoval
  departureEdge4 (MoreTransitions departureEdge5 NoTransitions) Refl Refl ** (Refl, snd (snd retiredBAtLaterDeparture)))
  where
    0 splitAtRemoval : Transitions (registeredState 0) (departureCut 3)
    splitAtRemoval = MoreTransitions (registeredEdge 0) (appendTransitions (appendTransitions priorAReleaseCore priorABirthBundle)
      (MoreTransitions departureEdge1 (MoreTransitions departureEdge2 (MoreTransitions departureEdge3 NoTransitions))))

||| The earlier genuine B registration carries its own retirement witness
||| in the alternate's actual suffix. The later LLeave is after that Retire.
export
0 earlierBRetiresBeforeDeparture : ChildRetirementProvenance 0 2 (afterRegistration (fst earlierBInDeparture))
earlierBRetiresBeforeDeparture = ChildRetiredBeforeParent (ChildRetiresLater (registeredEdge 5) _ finishSafe
  (ChildRetiresLater (registeredEdge 6) _ retireASafe
    (ChildRetiresLater (registeredEdge 7) _ removeASafe
      (ChildRetiresLater departureEdge0 _ rootSafe (ChildRetiresNow departureEdge1 _ Refl)))))
  where
    0 finishSafe : ParentRecoveryStep 0 (registeredEdge 5) -> Void
    finishSafe (ParentLeaves Refl) impossible
    finishSafe (ParentDivertsBefore Refl) impossible
    finishSafe (ParentDivertsAfter exact Refl) impossible
    finishSafe (ParentRaises exact Refl) impossible
    0 retireASafe : ParentRecoveryStep 0 (registeredEdge 6) -> Void
    retireASafe (ParentLeaves Refl) impossible
    retireASafe (ParentDivertsBefore Refl) impossible
    retireASafe (ParentDivertsAfter Refl wrong) impossible
    retireASafe (ParentRaises Refl wrong) impossible
    0 removeASafe : ParentRecoveryStep 0 (registeredEdge 7) -> Void
    removeASafe (ParentLeaves Refl) impossible
    removeASafe (ParentDivertsBefore Refl) impossible
    removeASafe (ParentDivertsAfter Refl wrong) impossible
    removeASafe (ParentRaises Refl wrong) impossible
    0 rootSafe : ParentRecoveryStep 0 departureEdge0 -> Void
    rootSafe (ParentLeaves Refl) impossible
    rootSafe (ParentDivertsBefore Refl) impossible
    rootSafe (ParentDivertsAfter Refl wrong) impossible
    rootSafe (ParentRaises Refl wrong) impossible
