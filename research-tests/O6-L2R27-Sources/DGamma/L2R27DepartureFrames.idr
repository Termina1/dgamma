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
