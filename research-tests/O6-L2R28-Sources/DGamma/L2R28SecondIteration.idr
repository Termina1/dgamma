module DGamma.L2R28SecondIteration

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27NativeCrossing
import DGamma.L2R27DepartureNative
import DGamma.L2R28IntervalObstruction
import DGamma.L2R28RawSecondHop
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual alternate registries need not be equal constructor values.
export
0 secondHopEndpoint : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
  (crossedBState 2) (secondHopState True)
secondHopEndpoint = MkRegistryExtensional Refl agree
  where
    0 agree : (wanted : Nat) ->
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (crossedBState 2)) =
      lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} wanted (registry (secondHopState True))
    agree 0 = Refl
    agree 1 = Refl
    agree 2 = Refl
    agree 3 = Refl
    agree 4 = Refl
    agree 5 = Refl
    agree (S (S (S (S (S (S later)))))) = Refl

||| Actual second old admitted hop, over Retire2 rather than its Remove.
||| We reuse the very middle trail of the real first admitted crossing.
export
0 secondHopAdmitted : AdmittedDistanceMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  (nativeTrailOfChain realCrossBRun) (nativeTrailOfChain secondHopRun)
secondHopAdmitted = MkAdmittedDistanceMove 4 (anchorComponent True)
  [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3,
   registeredAction 4, registeredAction 5, registeredAction 6, registeredAction 7]
  (ORetire 2) [registeredAction 9, registeredAction 11]
  (MkLocatedActionOccurrence (registeredState 8) (registeredState 9) beforeSecondHop (registeredEdge 8)
    (MoreTransitions (fst realCrossBEdges) (MoreTransitions (fst (snd realCrossBEdges))
      (MoreTransitions (snd (snd realCrossBEdges)) NoTransitions))) Refl Refl)
  (MkLocatedActionOccurrence (registeredState 8) (departureCut 0) beforeSecondHop departureEdge0
    (MoreTransitions departureEdge1 (MoreTransitions (fst secondHopEndEdges) (MoreTransitions (snd secondHopEndEdges) NoTransitions))) Refl Refl)
  Refl Refl (CrossChildRetire (freshFiber (anchorComponent False) (ChildOf 0)) Refl Refl notRoot)
  (KeyForces {ordinal = 9} (There Here) Refl) Refl Refl Refl Refl 1 0 Refl Refl Refl secondHopEndpoint
  where
    0 notRoot : Not (the Nat 0 = 4)
    notRoot Refl impossible

||| The exact old relation does reach ZERO by two native moves. This is
||| only the scalar iteration, not the original phase-bearing result.
export
0 registeredScalarIterationToZero :
  (DistanceIteration (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail (nativeTrailOfChain secondHopRun),
   totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain secondHopRun) = 0)
registeredScalarIterationToZero =
  (IterationMove realCrossBOldAdmitted (IterationMove secondHopAdmitted (IterationDone (nativeTrailOfChain secondHopRun))),
   afterDistanceEquation secondHopAdmitted)

||| On the one actual zero-scalar output of the two witnessed hops,
||| structural phases still fail at the forced, genuinely located Root5.
export
0 reachedZeroLacksRoot5Phase :
  (Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 (nativeTrailOfChain secondHopRun)),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (nativeTrailOfChain secondHopRun) 11,
   Not (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     (nativeTrailOfChain secondHopRun) (MkRootCatalogEntry 11 5 (anchorComponent False))))
reachedZeroLacksRoot5Phase = bothRawSwapsLackPhase (nativeTrailOfChain secondHopRun) Refl
