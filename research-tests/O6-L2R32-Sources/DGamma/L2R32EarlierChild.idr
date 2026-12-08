module DGamma.L2R32EarlierChild

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R29Occupancy
import DGamma.L2R32LocatedWord
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Alternate early native branch: parent has genuinely finished and both
||| children survive; child 1 starts its own (empty) program before any
||| sibling retirement. This fixture is NOT the primary A-last endpoint.
public export
earlierChildBranchEnd : SystemState Nat Bool (\key => Unit) Unit String
earlierChildBranchEnd = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 1
  (setFiberLifecycle (freshFiber (anchorComponent True) (ChildOf 0)) (Reloading [] id EmptyView))
  (registry (registeredState 6)))

||| Native checked LBegin by the generated child, not only parent life.
public export
0 earlierChildBegins : Transition (registeredState 6) earlierChildBranchEnd
earlierChildBegins = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 1) LBeginTag Refl

public export
0 earlierChildBranch : Transitions (registeredState 0) earlierChildBranchEnd
earlierChildBranch = MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2)
  (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4) (MoreTransitions (registeredEdge 5)
    (MoreTransitions earlierChildBegins NoTransitions))))))

||| The two actual generated child occurrences in the earlier branch.
export
0 earlierLocatedChildren :
  (LocatedGeneratedRegistration 1 0 (anchorComponent True) earlierChildBranch,
   LocatedGeneratedRegistration 2 0 (anchorComponent False) earlierChildBranch)
earlierLocatedChildren =
  (MkLocatedGeneratedRegistration (registeredState 2) (registeredState 3)
     (MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) NoTransitions))
     (registeredEdge 2)
     (MoreTransitions (registeredEdge 3) (MoreTransitions (registeredEdge 4) (MoreTransitions (registeredEdge 5)
       (MoreTransitions earlierChildBegins NoTransitions)))) Refl Refl,
   MkLocatedGeneratedRegistration (registeredState 4) (registeredState 5)
     (MoreTransitions (registeredEdge 0) (MoreTransitions (registeredEdge 1) (MoreTransitions (registeredEdge 2)
       (MoreTransitions (registeredEdge 3) NoTransitions))))
     (registeredEdge 4) (MoreTransitions (registeredEdge 5) (MoreTransitions earlierChildBegins NoTransitions)) Refl Refl)
