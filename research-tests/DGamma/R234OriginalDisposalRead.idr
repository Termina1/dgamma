module DGamma.R234OriginalDisposalRead

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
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
import DGamma.R232RepairedCut
import DGamma.R234OriginalDisposal
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual clipped nomination has a positive branch on its own
||| globally aligned original trace, with no supplied enlarged grammar.
export
0 r234Cut16RecognizesDisposal : IsJust
  (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan)
    cut16NominalDecomposition (licensedAlignment r213PairPlan))
r234Cut16RecognizesDisposal = ItIsJust

||| On the original run with the repaired end-18 nomination, the same
||| checker has no next pair to promote. This is not a maximality theorem.
export
0 r234Cut18NoDisposal :
  r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan)
    repairedCutDecomposition (licensedAlignment r213PairPlan) = Nothing
r234Cut18NoDisposal = Refl

||| Consume the actual Just produced from cut16. The same changed
||| decomposition supplies the opening, empty gap and enlarged width.
export
0 r234Cut16SelectedDisposal :
  (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
    (blockPreStart (decomposedBlock (reselected picked) 0 (There Here)) = r213PairCut 10,
     blockStart (decomposedBlock (reselected picked) 0 (There Here)) = r213PairCut 11,
     actorBlockTransitionCount (decomposedBlock (reselected picked) 0 (There Here)) = 8,
     transitionCount (betweenBlocks (reselectedOrder picked)) = 0,
     transitionCount (traceAfterBlock (decomposedBlock (reselected picked) 0 (There Here))) = 0))
r234Cut16SelectedDisposal = consume (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan)
  cut16NominalDecomposition (licensedAlignment r213PairPlan)) r234Cut16RecognizesDisposal
  Refl Refl (Builtin.fst (Builtin.snd cut16RightBoundary)) Refl (Builtin.fst (Builtin.snd (Builtin.snd cut16RightBoundary)))
  where
    0 consume : (observed : Maybe (OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
      (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition)) -> IsJust observed ->
      blockPreStart cut16RightBlock = r213PairCut 10 -> blockStart cut16RightBlock = r213PairCut 11 ->
      actorBlockTransitionCount cut16RightBlock = 6 ->
      transitionCount (betweenBlocks (decomposedBlocksFollowOrder cut16NominalDecomposition 4 0 Here (There Here) (BeforeHere Here))) = 0 ->
      transitionCount (traceAfterBlock cut16RightBlock) = 2 ->
      (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
        (blockPreStart (decomposedBlock (reselected picked) 0 (There Here)) = r213PairCut 10,
         blockStart (decomposedBlock (reselected picked) 0 (There Here)) = r213PairCut 11,
         actorBlockTransitionCount (decomposedBlock (reselected picked) 0 (There Here)) = 8,
         transitionCount (betweenBlocks (reselectedOrder picked)) = 0,
         transitionCount (traceAfterBlock (decomposedBlock (reselected picked) 0 (There Here))) = 0))
    consume (Just picked) ItIsJust pre start width gap count = (picked **
      (trans (cong DPair.fst (unchangedOpening picked)) pre,
       trans (cong (\cuts => DPair.fst (DPair.snd cuts)) (unchangedOpening picked)) start,
       trans (advancedWidth picked) (cong (+ 2) width),
       trans (unchangedGap picked) gap,
       successorEqualityInjective (successorEqualityInjective (trans (sym (advancedSuffix picked)) count))))

||| Transport the actual two Boolean guard reads along the returned
||| original-suffix split. No equality test on states or fibers is used.
export
0 r234ReadOriginalGuardChange :
  (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
    (provisionsDisjointFrom {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
       @{the (DecEq ToyKey) %search} (componentProvisions providerComponent)
       (bindings (registry (disposalMiddle (controls picked)))) = False,
     provisionsDisjointFrom {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
       @{the (DecEq ToyKey) %search} (componentProvisions providerComponent)
       (bindings (registry (disposalEnd (controls picked)))) = True))
r234ReadOriginalGuardChange = inspect (DPair.fst r234Cut16SelectedDisposal) Refl
  where
    0 guardAt : SystemState Nat ToyKey ToyValue ToyRuntime String -> Bool
    guardAt state = provisionsDisjointFrom {name = Nat} {key = ToyKey} {value = ToyValue} {world = ToyRuntime} {error = String}
      @{the (DecEq ToyKey) %search} (componentProvisions providerComponent) (bindings (registry state))

    0 guards : {a, b : SystemState Nat ToyKey ToyValue ToyRuntime String} -> Transitions a b -> Maybe (Bool, Bool)
    guards (MoreTransitions {middle} first (MoreTransitions {middle = finish} second rest)) = Just (guardAt middle, guardAt finish)
    guards _ = Nothing

    0 observedGuards : {owner : Nat} -> {history : List Nat} ->
      {a, b : SystemState Nat ToyKey ToyValue ToyRuntime String} -> {suffix : Transitions a b} ->
      (actual : OriginalDisposal Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) owner history suffix) ->
      guards suffix = Just (False, True) -> (guardAt (disposalMiddle actual) = False, guardAt (disposalEnd actual) = True)
    observedGuards actual known = read (justInjective (trans (cong guards (disposalSplit actual)) known))
      where
        0 read : (guardAt (disposalMiddle actual), guardAt (disposalEnd actual)) = (False, True) ->
          (guardAt (disposalMiddle actual) = False, guardAt (disposalEnd actual) = True)
        read same = (cong Builtin.fst same, cong Builtin.snd same)

    0 inspect : (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
      (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition) ->
      guards (traceAfterBlock cut16RightBlock) = Just (False, True) ->
      (chosen : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
         (guardAt (disposalMiddle (controls chosen)) = False, guardAt (disposalEnd (controls chosen)) = True))
    inspect picked known = (picked ** observedGuards (controls picked) known)
