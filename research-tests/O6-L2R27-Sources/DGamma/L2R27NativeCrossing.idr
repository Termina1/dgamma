module DGamma.L2R27NativeCrossing

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18NativePassage
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27Candidate
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Snapshots of the separately checked *actual move*, after the shared
||| prefix. Disjoint key A is taken while retired B is still present.
public export
crossedBState : Nat -> SystemState Nat Bool (\key => Unit) Unit String
crossedBState = cuts
  where
    withA : Registry Nat Bool (\key => Unit) Unit String
    withA = insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root)
      (registry (registeredState 9)) Refl
    afterB : Registry Nat Bool (\key => Unit) Unit String
    afterB = deleteBinding @{fst fixtureDictionaries} 2 withA
    cuts : Nat -> SystemState Nat Bool (\key => Unit) Unit String
    cuts 0 = MkSystemState () withA
    cuts 1 = MkSystemState () afterB
    cuts _ = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) afterB Refl)

||| Three actually enabled edges after the common source cut.
public export
0 realCrossBEdges :
  (Transition (registeredState 9) (crossedBState 0),
   Transition (crossedBState 0) (crossedBState 1),
   Transition (crossedBState 1) (crossedBState 2))
realCrossBEdges = (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 10) OInsertTag Refl,
  Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 9) ORemoveTag Refl,
  Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 11) OInsertTag Refl)

||| Literal common prefix at the old selected Remove's source.
public export
0 beforeRealCrossB : Transitions (registeredState 0) (registeredState 9)
beforeRealCrossB =
  MoreTransitions (registeredEdge 0)
    (MoreTransitions (registeredEdge 1)
      (MoreTransitions (registeredEdge 2)
        (MoreTransitions (registeredEdge 3)
          (MoreTransitions (registeredEdge 4)
            (MoreTransitions (registeredEdge 5)
              (MoreTransitions (registeredEdge 6)
                (MoreTransitions (registeredEdge 7)
                  (MoreTransitions (registeredEdge 8)
                    NoTransitions))))))))

||| This is one checked realization of the alternative word, not an
||| assumption that every hypothetical old result has these states.
public export
0 realCrossBRun : Transitions (registeredState 0) (crossedBState 2)
realCrossBRun = appendTransitions beforeRealCrossB (MoreTransitions (fst realCrossBEdges)
  (MoreTransitions (fst (snd realCrossBEdges)) (MoreTransitions (snd (snd realCrossBEdges)) NoTransitions)))

||| Two native orders of the pair at indexed states with the same exact
||| beginning, and separately checked Root5 continuations.
export
0 realCrossBPassage : NativeRootPassage Nat Bool Unit String (\key => Unit) registeredRun realCrossBRun
realCrossBPassage = MkNativeRootPassage 4 (anchorComponent True) (ORemove 2)
  (registeredState 9) (registeredState 10) (registeredState 11) (crossedBState 0) (crossedBState 1)
  beforeRealCrossB (registeredEdge 9) (registeredEdge 10) (fst realCrossBEdges) (fst (snd realCrossBEdges))
  (MoreTransitions (registeredEdge 11) NoTransitions) (MoreTransitions (snd (snd realCrossBEdges)) NoTransitions)
  (nativeTrailOfChain (MoreTransitions (registeredEdge 11) NoTransitions))
  (nativeTrailOfChain (MoreTransitions (snd (snd realCrossBEdges)) NoTransitions)) Refl Refl Refl Refl Refl Refl Refl

||| Success of the raw passage also preserves the ambient world and all
||| exact fiber lookups. Opaque registry witnesses are not equated.
export
0 realCrossBEndpoint : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (registeredState 12) (crossedBState 2)
realCrossBEndpoint = MkRegistryExtensional Refl agree
  where
    0 agree : (wanted : Nat) ->
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (registeredState 12)) =
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (crossedBState 2))
    agree 0 = Refl
    agree 1 = Refl
    agree 2 = Refl
    agree 3 = Refl
    agree 4 = Refl
    agree 5 = Refl
    agree (S (S (S (S (S (S later)))))) = Refl

||| The actual crossing is even old distance-admitted (2 to 1). The
||| obstruction is specifically the destination-phase FAMILY, not movement,
||| endpoint equality, or the scalar decrease required of this crossing.
export
0 realCrossBOldAdmitted : AdmittedDistanceMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (snd fixtureDictionaries) registeredTrail (nativeTrailOfChain realCrossBRun)
realCrossBOldAdmitted = MkAdmittedDistanceMove 4 (anchorComponent True)
  [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3, registeredAction 4,
   registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 8]
  (ORemove 2) [registeredAction 11]
  (MkLocatedActionOccurrence (registeredState 9) (registeredState 10) beforeRealCrossB (registeredEdge 9)
    (MoreTransitions (registeredEdge 10) (MoreTransitions (registeredEdge 11) NoTransitions)) Refl Refl)
  (MkLocatedActionOccurrence (registeredState 9) (crossedBState 0) beforeRealCrossB (fst realCrossBEdges)
    (MoreTransitions (fst (snd realCrossBEdges)) (MoreTransitions (snd (snd realCrossBEdges)) NoTransitions)) Refl Refl)
  Refl Refl (CrossChildRemove (retireFiber (freshFiber (anchorComponent False) (ChildOf 0))) Refl Refl notRoot)
  (fst (snd registeredSelected)) Refl Refl Refl Refl 2 1 Refl Refl Refl realCrossBEndpoint
  where
    0 notRoot : Not (the Nat 0 = 4)
    notRoot Refl impossible
