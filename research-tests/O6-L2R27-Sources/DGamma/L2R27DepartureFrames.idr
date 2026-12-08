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
