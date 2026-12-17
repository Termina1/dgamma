module DGamma.L2R39Canonical

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33EndpointRelation
import DGamma.L2R33ReachedRegistration
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35HistoryBox
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38ActualRoot45
import DGamma.L2R38IntegrateRoot45
import DGamma.L2R38ActualCapital45
import DGamma.L2R39ReachedWindows
import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual original indexes the frozen schedule. Its canonical trace
||| must be the same physical returned BA, not just another trace with a
||| related endpoint. Both withdrawal lists must be empty here.
public export
0 Root45CanonicalAt : Root45Evidence -> Type
Root45CanonicalAt (_ ** original ** _ ** run ** stage ** _) =
  (schedule : CanonicalSchedule Nat Bool Unit String (\key => Unit) (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (appendTransitions original
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root4Appended run))))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf (root5InRoot45 stage)))) **
    (the (cut : SystemState Nat Bool (\key => Unit) Unit String ** Transitions (siblingState 0) cut)
      (canonicalFinal schedule ** canonicalTrace schedule) = (afterReachedLeaf (root5InRoot45 stage) ** reachedBA45 run stage),
     (endpointWithdrawnNames (canonicalEndpoint schedule) = [], endpointWithdrawnGenerations (canonicalEndpoint schedule) = [])))
