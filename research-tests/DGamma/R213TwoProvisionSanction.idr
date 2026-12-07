module DGamma.R213TwoProvisionSanction

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3Support
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4SupportQuiescence
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| These ranges are native to this single original, and their disjointness
||| follows from physical zero-gap order, not action-value inequality.
public export
0 r213PairDecomposition : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [4,0] (licensedTrace r213PairPlan)
r213PairDecomposition = MkActorBlockDecomposition pick ordered
  (\a, b, ain, bin, order => o19OrderedBlockRangesDisjoint (licensedTrace r213PairPlan)
    (pick a ain) (pick b bin) (ordered a b ain bin order))
  (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredLifecycleStep _ _ Refl Here
    (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredLifecycleStep _ _ Refl Here
    (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredLifecycleStep _ _ Refl (There Here)
    (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredLifecycleStep _ _ Refl (There Here)
    (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
    (CoveredOrchestrationStep _ _ Refl (CoveredOrchestrationStep _ _ Refl
      LifecycleActorsCoveredEnd))))))))))))))))))
  where
    0 pick : (actor : Nat) -> Elem actor [4,0] ->
      LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) actor (licensedTrace r213PairPlan)
    pick 4 member = r213PairLeftBlock
    pick 0 member = r213PairRightBlock
    pick (S Z) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S Z)) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S (S Z))) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    pick (S (S (S (S (S another))))) member = case member of
      Here impossible
      There later => case later of Here impossible; There absent => void (uninhabited absent)
    0 ordered : (a, b : Nat) -> (ain : Elem a [4,0]) -> (bin : Elem b [4,0]) -> BeforeIn a b [4,0] ->
      BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        (licensedTrace r213PairPlan) a b (pick a ain) (pick b bin)
    ordered _ _ ain bin (BeforeHere following) = case following of
      Here => MkBlockBefore NoTransitions Refl
      There absent => void (uninhabited absent)
    ordered _ _ ain bin (BeforeThere following) = case following of
      BeforeHere absent => void (uninhabited absent)
      BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible
