module DGamma.R232RepairedCut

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
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Derive alignment of the *existing* suffix from the licensed original
||| right tail. No replacement check, rename or fictitious control edge.
public export
0 cut16Root2ControlAlignment :
  AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) (traceAfterBlock cut16RightBlock)
cut16Root2ControlAlignment = snd (alignedAppendSplit cut16RightFirst cut16RightSuffix
  (replace {p = AlignedTransitions Nat ToyKey ToyRuntime String ToyValue
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)}
    (sym cut16TailSplit) (licensedAlignment r213PairRightTail)))

||| Actual cut-16 right block, its historical forced birth 2, and the very
||| next two licensed suffix controls. Return the new block and native reads.
public export
0 cut16LocatedDisposal :
  (LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
     (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan),
   lookupFiber @{the (DecEq Nat) %search} 2 (registry (r213PairCut 17)) = Just (retireFiber (freshFiber providerComponent Root)),
   lookupFiber {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
     @{the (DecEq Nat) %search} 2 (registry (r213PairCut 18)) = Nothing)
cut16LocatedDisposal =
  growLocatedThroughDisposal (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    0 2 (\equal => case equal of Refl impossible)
    {middle = r213PairCut 17} {end = r213PairCut 18} cut16RightBlock
    (licensedTrace r213PairRightCore) (fst r213PairRightGrammar) cut16RightFirst cut16RightGrammar
    Refl Here (freshFiber providerComponent Root) (snd (snd (snd (snd cut16RightBoundary)))) Refl
    ORetireTag ORemoveTag Refl Refl NoTransitions Refl

||| Retirement leaves ServiceA declared, even though its provider never
||| became active. Only the original Remove releases the insertion guard.
export
0 cut17OccupiedCut18Released :
  (lookupFiber @{the (DecEq Nat) %search} 2 (registry (r213PairCut 17)) = Just (retireFiber (freshFiber providerComponent Root)),
   lookupFiber {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
     @{the (DecEq Nat) %search} 2 (registry (r213PairCut 18)) = Nothing,
   provisionsDisjointFrom {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} @{the (DecEq ToyKey) %search} (componentProvisions providerComponent)
     (bindings (registry (r213PairCut 17))) = False,
   provisionsDisjointFrom {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String} @{the (DecEq ToyKey) %search} (componentProvisions providerComponent)
     (bindings (registry (r213PairCut 18))) = True)
cut17OccupiedCut18Released = (fst (snd cut16LocatedDisposal), snd (snd cut16LocatedDisposal), Refl, Refl)

||| Select the actually enlarged block, not the old full-width witness.
public export
0 repairedRightBlock : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan)
repairedRightBlock = fst cut16LocatedDisposal

||| Native readback at the repaired selector: the original cut and opening
||| are unchanged, the body ends at 18, and **both** controls are inside.
public export
0 repairedRightNativeRead :
  (blockPreStart repairedRightBlock = r213PairCut 10,
   blockStart repairedRightBlock = r213PairCut 11,
   blockEnd repairedRightBlock = r213PairCut 18,
   transitionCount (traceBeforeBlock repairedRightBlock) = 10,
   actorBlockTransitionCount repairedRightBlock = 8,
   transitionCount (traceAfterBlock repairedRightBlock) = 0)
repairedRightNativeRead = (Refl, Refl, Refl, Refl, Refl, Refl)

||| Keep the real left selection; use only the newly grown block on the right.
public export
0 repairedCutSelect : (owner : Nat) -> Elem owner [4,0] ->
  LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) owner (licensedTrace r213PairPlan)
repairedCutSelect 4 member = r213PairLeftBlock
repairedCutSelect 0 member = repairedRightBlock
repairedCutSelect (S Z) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)
repairedCutSelect (S (S Z)) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)
repairedCutSelect (S (S (S Z))) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)
repairedCutSelect (S (S (S (S (S another))))) member = case member of
  Here impossible
  There later => case later of Here impossible; There absent => void (uninhabited absent)

||| Zero native gap still holds at the same opening, and no selected block
||| follows actor 0 on this original roster.
public export
0 repairedCutOrder : (earlier, later : Nat) -> (earlierIn : Elem earlier [4,0]) ->
  (laterIn : Elem later [4,0]) -> BeforeIn earlier later [4,0] ->
  BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedTrace r213PairPlan) earlier later (repairedCutSelect earlier earlierIn) (repairedCutSelect later laterIn)
repairedCutOrder _ _ earlierIn laterIn (BeforeHere following) = case following of
  Here => MkBlockBefore NoTransitions Refl
  There absent => void (uninhabited absent)
repairedCutOrder _ _ earlierIn laterIn (BeforeThere following) = case following of
  BeforeHere absent => void (uninhabited absent)
  BeforeThere absent => case absent of BeforeHere m impossible; BeforeThere m impossible

||| Real ordered and disjoint repaired selections, same roster and global
||| native trace; lifecycle coverage still has exactly those indices.
public export
0 repairedCutDecomposition : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [4,0] (licensedTrace r213PairPlan)
repairedCutDecomposition = MkActorBlockDecomposition repairedCutSelect repairedCutOrder
  (\a, b, ain, bin, order => o19OrderedBlockRangesDisjoint (licensedTrace r213PairPlan)
    (repairedCutSelect a ain) (repairedCutSelect b bin) (repairedCutOrder a b ain bin order))
  (decomposedLifecycleCoverage cut16NominalDecomposition)

||| Safety at the *new* members. The child exclusion is promoted from cut16
||| by the two actual control labels, not copied from the old full selection.
public export
0 repairedCutSafety : AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
  (licensedTrace r213PairPlan) repairedCutDecomposition r214bPairBundle
repairedCutSafety = MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here)
  (repairedCutOrder 4 0 Here (There Here) (BeforeHere Here))
  (fst (snd r213PairSourceSafetyShape))
  (noChildThroughControls (blockBody cut16RightBlock) cut16NoLeftChild {root = 2}
    (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORetire 2) ORetireTag Refl) Refl
    (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 2) ORemoveTag Refl) Refl)
  (fst r213PairSourceSafetyShape) Refl
