module DGamma.L2R28RawSecondHop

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
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27NativeCrossing
import DGamma.L2R27DepartureNative
import DGamma.L2R28IntervalObstruction
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native controls after the previously checked early Root4 and Retire2.
||| The final registry is constructed from these cuts, not imported.
public export
secondHopState : Bool -> SystemState Nat Bool (\key => Unit) Unit String
secondHopState = cuts
  where
    removed : Registry Nat Bool (\key => Unit) Unit String
    removed = deleteBinding @{fst fixtureDictionaries} 2 (registry (departureCut 1))
    cuts : Bool -> SystemState Nat Bool (\key => Unit) Unit String
    cuts False = MkSystemState () removed
    cuts True = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (anchorComponent False) Root) removed Refl)

public export
0 secondHopEndEdges : (Transition (departureCut 1) (secondHopState False), Transition (secondHopState False) (secondHopState True))
secondHopEndEdges =
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 9) ORemoveTag Refl,
   Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (registeredAction 11) OInsertTag Refl)

||| The actual shared cut at 8, following the real first release A.
public export
0 beforeSecondHop : Transitions (registeredState 0) (registeredState 8)
beforeSecondHop = MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1)
  (MoreTransitions (registeredEdge 2) (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4)
    (MoreTransitions (registeredEdge 5) (MoreTransitions (registeredEdge 6) (MoreTransitions (registeredEdge 7) NoTransitions)))))))

public export
0 secondHopRun : Transitions (registeredState 0) (secondHopState True)
secondHopRun = appendTransitions beforeSecondHop (MoreTransitions departureEdge0 (MoreTransitions departureEdge1
  (MoreTransitions (fst secondHopEndEdges) (MoreTransitions (snd secondHopEndEdges) NoTransitions))))
