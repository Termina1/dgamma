module DGamma.R231Cut16Sanction

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R231Cut16Body
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Select the original whole left block and the exact new right block.
public export
0 cut16Select : (owner : Nat) -> Elem owner [4,0] ->
  LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) owner (licensedTrace r213PairPlan)
cut16Select 4 member = r213PairLeftBlock
cut16Select 0 member = cut16RightBlock
cut16Select (S Z) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)
cut16Select (S (S Z)) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)
cut16Select (S (S (S Z))) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)
cut16Select (S (S (S (S (S another))))) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)

||| The right block retains its opening; the new order proof uses the
||| same two member arguments that select the actual windows.
public export
0 cut16SelectedOrder : (earlier, later : Nat) -> (earlierIn : Elem earlier [4,0]) ->
  (laterIn : Elem later [4,0]) -> BeforeIn earlier later [4,0] ->
  BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace r213PairPlan) earlier later (cut16Select earlier earlierIn) (cut16Select later laterIn)
cut16SelectedOrder _ _ earlierIn laterIn (BeforeHere following) = case following of
  Here => MkBlockBefore NoTransitions Refl
  There absent => void (uninhabited absent)
cut16SelectedOrder _ _ earlierIn laterIn (BeforeThere following) = case following of
  BeforeHere absent => void (uninhabited absent)
  BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible

||| Disjointness uses the newly selected native order. Coverage is indexed
||| only by the unchanged [4,0] and full licensed run, so it is shared exactly.
public export
0 cut16NominalDecomposition : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [4,0] (licensedTrace r213PairPlan)
cut16NominalDecomposition = MkActorBlockDecomposition cut16Select cut16SelectedOrder
  (\a, b, ain, bin, order => o19OrderedBlockRangesDisjoint (licensedTrace r213PairPlan)
    (cut16Select a ain) (cut16Select b bin) (cut16SelectedOrder a b ain bin order))
  (decomposedLifecycleCoverage r213PairDecomposition)

||| The actual clipped right body does not generate the other actor 4.
public export
0 cut16NoLeftChild : NoGeneratedChild 4 (blockBody cut16RightBlock)
cut16NoLeftChild = NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
  (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
    (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
      (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
        (NoGeneratedChildStep _ _ (\parent, component, exact => case exact of Refl impossible)
          NoGeneratedChildEnd))))

||| Rebuild safety at the new selector using the same actual 15-field
||| replay bundle on the complete run. The old full-cut safety is untouched.
public export
0 cut16Safety : AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
  (licensedTrace r213PairPlan) cut16NominalDecomposition r214bPairBundle
cut16Safety = MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here)
  (cut16SelectedOrder 4 0 Here (There Here) (BeforeHere Here))
  (fst (snd r213PairSourceSafetyShape)) cut16NoLeftChild (fst r213PairSourceSafetyShape) Refl
