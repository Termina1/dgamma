module DGamma.R235OriginalSelectionSafety

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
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
import DGamma.R233PairSelection
import DGamma.R234OriginalDisposal
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Retain the successful value together with its exact origin at the old
||| nomination. There is no comparison with a historical end-18 selection.
public export
0 r235Clip16Picked :
  (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
   r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
     4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
     (licensedAlignment r213PairPlan) = Just picked)
r235Clip16Picked = keep (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
  (licensedAlignment r213PairPlan)) ItIsJust
  where
    0 keep : {a : Type} -> (observed : Maybe a) -> IsJust observed -> (picked : a ** observed = Just picked)
    keep (Just picked) ItIsJust = (picked ** Refl)

||| The remainder of the actual pick is the literal tail after the two
||| recognized edges. The proof drops a common frontTape of the same native
||| run; it does not identify traces solely because their counts agree.
export
0 r235Clip16SuffixRetained :
  the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String **
       Transitions cut (r213PairCut 18))
    (blockEnd (decomposedBlock (reselected (DPair.fst r235Clip16Picked)) 0 (There Here)) **
     traceAfterBlock (decomposedBlock (reselected (DPair.fst r235Clip16Picked)) 0 (There Here))) =
    (disposalEnd (controls (DPair.fst r235Clip16Picked)) ** disposalRest (controls (DPair.fst r235Clip16Picked)))
r235Clip16SuffixRetained = physical (DPair.fst r235Clip16Picked)
  where
    0 countJoin : {name, key, world, error : Type} -> {value : key -> Type} ->
      {a, b, c : SystemState name key value world error} ->
      (before : Transitions a b) -> (after : Transitions b c) ->
      transitionCount (appendTransitions before after) = transitionCount before + transitionCount after
    countJoin NoTransitions after = Refl
    countJoin (MoreTransitions _ rest) after = cong S (countJoin rest after)

    0 dropNative : {name, key, world, error : Type} -> {value : key -> Type} ->
      {a, b : SystemState name key value world error} -> Nat -> Transitions a b ->
      (cut : SystemState name key value world error ** Transitions cut b)
    dropNative {a} Z native = (a ** native)
    dropNative (S _) NoTransitions = (_ ** NoTransitions)
    dropNative (S more) (MoreTransitions _ rest) = dropNative more rest

    0 droppedAppend : {name, key, world, error : Type} -> {value : key -> Type} ->
      {a, b, c : SystemState name key value world error} ->
      (frontTape : Transitions a b) -> (tail : Transitions b c) ->
      dropNative (transitionCount frontTape) (appendTransitions frontTape tail) = (b ** tail)
    droppedAppend NoTransitions tail = Refl
    droppedAppend (MoreTransitions _ rest) tail = droppedAppend rest tail

    0 sameNativeSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
      {a, b, c, z : SystemState name key value world error} -> (native : Transitions a z) ->
      (head1 : Transitions a b) -> (tail1 : Transitions b z) -> appendTransitions head1 tail1 = native ->
      (head2 : Transitions a c) -> (tail2 : Transitions c z) -> appendTransitions head2 tail2 = native ->
      transitionCount tail1 = transitionCount tail2 ->
      the (cut : SystemState name key value world error ** Transitions cut z) (b ** tail1) = (c ** tail2)
    sameNativeSuffix native head1 tail1 split1 head2 tail2 split2 sizes =
      trans (sym (droppedAppend head1 tail1))
        (trans (cong (dropNative (transitionCount head1)) split1)
          (trans (cong (\count => dropNative count native) sameHead)
            (trans (cong (dropNative (transitionCount head2)) (sym split2)) (droppedAppend head2 tail2))))
      where
        0 sameHead : transitionCount head1 = transitionCount head2
        sameHead = plusRightCancel (transitionCount head1) (transitionCount head2) (transitionCount tail2)
          (trans (cong (transitionCount head1 +) (sym sizes))
            (trans (sym (countJoin head1 tail1))
              (trans (cong transitionCount (trans split1 (sym split2))) (countJoin head2 tail2))))

    0 physical : {name, key, world, error : Type} -> {value : key -> Type} ->
      {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
      {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
      {old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run} ->
      (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old) ->
      the (cut : SystemState name key value world error ** Transitions cut z)
        (blockEnd (decomposedBlock (reselected picked) right (There Here)) **
         traceAfterBlock (decomposedBlock (reselected picked) right (There Here))) =
        (disposalEnd (controls picked) ** disposalRest (controls picked))
    physical {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right} {run} {old} picked =
      sameNativeSuffix run
        (appendTransitions (traceBeforeBlock grown) (actorBlockTrace grown)) (traceAfterBlock grown)
        (trans (appendTransitionsAssociative (traceBeforeBlock grown) (actorBlockTrace grown) (traceAfterBlock grown))
          (blockDecomposition grown))
        (appendTransitions oldPrefix (r234DisposalPrefix (controls picked))) (disposalRest (controls picked))
        (trans (appendTransitionsAssociative oldPrefix (r234DisposalPrefix (controls picked)) (disposalRest (controls picked)))
          (trans (cong (appendTransitions oldPrefix) (disposalSplit (controls picked)))
            (trans (appendTransitionsAssociative (traceBeforeBlock previous) (actorBlockTrace previous) (traceAfterBlock previous))
              (blockDecomposition previous))))
        (successorEqualityInjective (successorEqualityInjective
          (trans (sym (advancedSuffix picked)) (sym (cong transitionCount (disposalSplit (controls picked)))))))
      where
        0 previous : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
        previous = decomposedBlock old right (There Here)

        0 grown : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
        grown = decomposedBlock (reselected picked) right (There Here)

        0 oldPrefix : Transitions a (blockEnd previous)
        oldPrefix = appendTransitions (traceBeforeBlock previous) (actorBlockTrace previous)
