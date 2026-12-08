module DGamma.L2R30ThreeReleased

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30OwnedSquare
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Explicit original cuts for a third, keyless child. All guards on
||| the prefix and path are checked separately below. This extra raw child
||| birth does NOT claim a third registeredProtocol iterator yield.
public export
tripleCut : Nat -> SystemState Nat Bool (\k => Unit) Unit String
tripleCut = state
  where
    original : Registry Nat Bool (\k => Unit) Unit String
    original = registry (controlScheduleState False 1)
    grown : Registry Nat Bool (\k => Unit) Unit String
    grown = insertBinding @{fst fixtureDictionaries} 3 (freshFiber (smallComponent False) (ChildOf 0)) original Refl
    retired3 : Registry Nat Bool (\k => Unit) Unit String
    retired3 = replaceBinding @{fst fixtureDictionaries} 3 (retireFiber (freshFiber (smallComponent False) (ChildOf 0))) grown
    noA : Registry Nat Bool (\k => Unit) Unit String
    noA = deleteBinding @{fst fixtureDictionaries} 1 retired3
    noB : Registry Nat Bool (\k => Unit) Unit String
    noB = deleteBinding @{fst fixtureDictionaries} 2 noA
    noC : Registry Nat Bool (\k => Unit) Unit String
    noC = deleteBinding @{fst fixtureDictionaries} 3 noB
    with4 : Registry Nat Bool (\k => Unit) Unit String
    with4 = insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root) noC Refl
    with5 : Registry Nat Bool (\k => Unit) Unit String
    with5 = insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) with4 Refl
    state : Nat -> SystemState Nat Bool (\k => Unit) Unit String
    state 0 = MkSystemState () original
    state 1 = MkSystemState () grown
    state 2 = MkSystemState () retired3
    state 3 = MkSystemState () noA
    state 4 = MkSystemState () noB
    state 5 = MkSystemState () noC
    state 6 = MkSystemState () with4
    state _ = MkSystemState () with5

||| Native bootstrap from the common R28 reached cut, with a genuine third
||| ChildOf0 insertion and retirement. Only raw native licensing is claimed.
public export
0 tripleBootstrap : Transitions (tripleCut 0) (tripleCut 2)
tripleBootstrap = MoreTransitions
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 3 (ChildOf 0) (smallComponent False)) OInsertTag Refl)
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) ORetireTag Refl) NoTransitions)

||| Actual three-child source spine (1,2,3) and two checked root births.
public export
0 tripleOriginal : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (tripleCut 2))
  [1,2,3] [(4, anchorComponent True), (5, anchorComponent False)] (tripleCut 7)
tripleOriginal = ReleaseStep 1 Refl (ReleaseStep 2 Refl (ReleaseStep 3 Refl (ReleasesDone
  (RootStep 4 (anchorComponent True) Refl (RootStep 5 (anchorComponent False) Refl RootsDone)))))

public export
0 tripleAReady : ReadyLeaf Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) 0 1 (registry (tripleCut 2))
tripleAReady = MkReadyLeaf (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Refl Refl Refl Refl

public export
0 tripleOtherLeaves : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) 0 (registry (tripleCut 2)) [2,3]
tripleOtherLeaves = LeafRosterMore
  (MkReadyLeaf (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl Refl Refl Refl) different
  (LeafRosterMore (MkReadyLeaf (retireFiber (freshFiber (smallComponent False) (ChildOf 0))) Refl Refl Refl Refl Refl) noFurther LeafRosterEnd)
  where
    0 different : Not (Elem (the Nat 2) [3])
    different Here impossible
    different (There Here) impossible
    different (There (There _)) impossible
    0 noFurther : Not (Elem (the Nat 3) [])
    noFurther Here impossible
    noFurther (There _) impossible

||| A real two-crossing path over three Remove edges. Each side is framed
||| by the identical actual native prefix (including the third retirement).
export
0 tripleReleaseBraid : (end : SystemState Nat Bool (\k => Unit) Unit String **
  run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (tripleCut 2))
    [2,3,1] [(4, anchorComponent True), (5, anchorComponent False)] end **
  ReleaseBraid {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) 2
    (appendTransitions (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) (releaseRouteTrace tripleOriginal))
    (appendTransitions (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) (releaseRouteTrace run)))
tripleReleaseBraid = case deferRelease (fst fixtureDictionaries) (snd fixtureDictionaries) 0 () (registry (tripleCut 2))
  1 [2,3] tripleOriginal tripleAReady tripleOtherLeaves distinct
    (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) (tripleCut 1) (tripleCut 2) ORetireTag Refl) of
  (end ** run ** braid) => (end ** run ** braidWithNativePrefix (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) braid)
  where
    0 distinct : Not (Elem (the Nat 1) [2,3])
    distinct Here impossible
    distinct (There Here) impossible
    distinct (There (There Here)) impossible
    distinct (There (There (There _))) impossible
