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
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.Bool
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

||| Exact safety shape, independent of the still-unsupplied effect bundle.
||| The selected early application really is at the left pre-opening cut.
public export
0 r213PairSourceSafetyShape :
  (CheckedEarlyApplication Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (r213PairCut 2) (LBegin 0) LBeginTag,
   NoGeneratedChild 0 (blockBody r213PairLeftBlock),
   NoGeneratedChild 4 (blockBody r213PairRightBlock))
r213PairSourceSafetyShape = (MkCheckedEarlyApplication _ Refl,
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    NoGeneratedChildEnd))))))),
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    NoGeneratedChildEnd))))))))

||| Actual unique birth coordinates, not transition-value membership.
public export
0 r213PairUnique : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
r213PairUnique = MkUniqueRawNameInsertions (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
  trans (stamp selected (locatedActionOrdinal left)
    (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue (licensedTrace r213PairPlan) selected leftParent leftComponent left))
    (sym (stamp selected (locatedActionOrdinal right)
      (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue (licensedTrace r213PairPlan) selected rightParent rightComponent right))))
  where
    birth : Nat -> Nat
    birth 4 = 0
    birth 0 = 1
    birth 5 = 3
    birth 6 = 7
    birth 1 = 11
    birth 2 = 15
    birth _ = 0
    0 stamp : (selected, position : Nat) ->
      rawInsertionNameAt Nat ToyKey ToyRuntime String ToyValue position (licensedTrace r213PairPlan) = Just selected -> position = birth selected
    stamp selected Z observed = case observed of Refl => Refl
    stamp selected (S Z) observed = case observed of Refl => Refl
    stamp selected (S (S Z)) observed = case observed of Refl impossible
    stamp selected (S (S (S Z))) observed = case observed of Refl => Refl
    stamp selected (S (S (S (S Z)))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S Z))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S Z)))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S Z))))))) observed = case observed of Refl => Refl
    stamp selected (S (S (S (S (S (S (S (S Z)))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S Z))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S Z)))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) observed = case observed of Refl => Refl
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))) observed = case observed of Refl => Refl
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))))) observed = case observed of Refl impossible
    stamp selected (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))))))) observed = case observed of Refl impossible

||| Native boundary checks independent of trace independence.
public export
0 r213PairBoundaries :
  (registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 0) = True,
   bindings (registry (r213PairCut 0)) = [],
   registryWellFormed @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 18) = True,
   quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} (r213PairCut 18) = True,
   noFailedFibers (r213PairCut 18) = True)
r213PairBoundaries = (Refl, Refl, Refl, Refl, Refl)

public export
0 r213PairTotal : TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
r213PairTotal = require (checkTraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)) Refl
  where
    0 require : (found : Maybe (TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan))) ->
      isJust found = True -> TraceComponentsTotal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
    require Nothing positive = case positive of Refl impossible
    require (Just totality) positive = totality

||| Exactly one unsupplied bundle field: generated trace independence.
||| All other fields are constructed here and this is not a sanctioned source
||| until the argument is actually inhabited for this exact original.
public export
0 r213PairBundleGivenIndependent :
  TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan) ->
  ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)
r213PairBundleGivenIndependent independence = MkReplayInvariantBundle
  (licensedAlignment r213PairPlan) r213PairDiscipline Refl Refl Refl Refl Refl
  r213PairTotal independence (licensedProvenance r213PairPlan) ranked parents
  (disciplinedEndpointPrecedenceAcyclic r174ProvisionProtocol (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) (r213PairCut 18) reached r213PairDiscipline)
  (supportCombinedWellFounded r174ProvisionProtocol (the (DecEq Nat) %search) (r213PairCut 18) ranked parents)
  (deletionPremisesGiveSupportMatchesActive r174ProvisionProtocol (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) (r213PairCut 0) (r213PairCut 18) (licensedTrace r213PairPlan)
    (licensedAlignment r213PairPlan) r213PairDiscipline Refl Refl Refl Refl r213PairTotal)
  where
    0 reached : ReachedFromEmpty Nat ToyKey ToyRuntime String ToyValue
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (r213PairCut 18)
    reached = MkReachedFromEmpty (r213PairCut 0) (licensedTrace r213PairPlan) (licensedAlignment r213PairPlan) Refl Refl
    0 ranked : RegistryProtocolRanked r174ProvisionProtocol (the (DecEq Nat) %search) (r213PairCut 18)
    ranked = reachedRegistryProtocolRanked r174ProvisionProtocol (the (DecEq Nat) %search)
      (the (DecEq ToyKey) %search) reached (licensedProvenance r213PairPlan)
    0 parents : RegistryParentRanksIncrease r174ProvisionProtocol (the (DecEq Nat) %search) (r213PairCut 18)
    parents = reachedRegistryParentRanksIncrease r174ProvisionProtocol (the (DecEq Nat) %search)
      (the (DecEq ToyKey) %search) reached (licensedProvenance r213PairPlan)

public export
r213PairSwap : AdjacentActorOrderSwap Nat [4,0] [0,4]
r213PairSwap = MkAdjacentActorOrderSwap [] 4 0 [] Refl Refl (\same => case same of Refl impossible)

||| No unsupplied safety field remains beyond the bundle's one explicitly
||| named independent premise. This does not claim that premise is inhabited.
public export
0 r213PairSafetyGivenIndependent :
  (independence : TraceIndependent Nat ToyKey ToyRuntime String ToyValue (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan)) ->
  AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) r213PairDecomposition (r213PairBundleGivenIndependent independence)
r213PairSafetyGivenIndependent independence =
  MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here)
    (decomposedBlocksFollowOrder r213PairDecomposition 4 0 Here (There Here) (BeforeHere Here))
    (fst (snd r213PairSourceSafetyShape)) (snd (snd r213PairSourceSafetyShape))
    (fst r213PairSourceSafetyShape) Refl

||| Both first forced births are selected by actual bounded physical block
||| ordinals. We exercise the independent disjointness producer at those exact
||| coordinates, without constructing or hypothesizing a swapped Whole.
public export
0 r213PairPhysicalTailHeads :
  (transitionCount (traceBeforeBlock r213PairLeftBlock) + 5 = 7,
   transitionCount (traceBeforeBlock r213PairRightBlock) + 5 = 15,
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 7 (licensedTrace r213PairPlan) = Just (OInsert 6 Root providerComponent),
   rawClosingActionAt Nat ToyKey ToyRuntime String ToyValue 15 (licensedTrace r213PairPlan) = Just (OInsert 2 Root providerComponent),
   Not (transitionCount (traceBeforeBlock r213PairLeftBlock) + 5 =
     transitionCount (traceBeforeBlock r213PairRightBlock) + 5))
r213PairPhysicalTailHeads = (Refl, Refl, Refl, Refl,
  o19OrderedBlockRangesDisjoint (licensedTrace r213PairPlan) r213PairLeftBlock r213PairRightBlock
    (decomposedBlocksFollowOrder r213PairDecomposition 4 0 Here (There Here) (BeforeHere Here)) 5 5
    (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))))
    (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero)))))))
