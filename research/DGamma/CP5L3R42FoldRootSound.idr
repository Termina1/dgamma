module DGamma.CP5L3R42FoldRootSound

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R42ApplyRootEdit
import DGamma.CP5L3R42ExternalRootEdit
import DGamma.CP5L3R42FoldRootSlots
import DGamma.CP5L3R42ForgetRootSlot
import DGamma.CP5L3R42InternalHeadFrame
import DGamma.CP5L3R42MatchedSlotReadback
import DGamma.CP5L3R42RootBirthSlot
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Lockstep static readback on the native paired spine. No identification of
||| the two physical histories or of their registration ordinals is needed.
public export
0 l3r42FoldRootSound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {startL, endL, startR, endR : SystemState name key value world error} ->
  {tapeL : Transitions startL endL} -> {tapeR : Transitions startR endR} ->
  (spine : SameExternalOrchestration nameEq tapeL tapeR) -> (selected : name) ->
  (slot, siteL, siteR : Nat) -> (current : Maybe (L3R42RootBirthSlot (Component key value world error), Bool)) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry startL)) = l3r42ForgetRootSlot current ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry startR)) = l3r42ForgetRootSlot current ->
  (l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry endL)) =
     l3r42ForgetRootSlot (l3r42FoldRootSlots nameEq spine selected slot siteL siteR current),
   l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry endR)) =
     l3r42ForgetRootSlot (l3r42FoldRootSlots nameEq spine selected slot siteL siteR current))
l3r42FoldRootSound SameExternalOrchestrationEnd selected slot siteL siteR current _ _ initialL initialR =
  (initialL, initialR)
l3r42FoldRootSound (SkipLeftInternal edge _ notRoot later) selected slot siteL siteR current alignedL alignedR beforeL beforeR =
  case alignedL of
    AlignedStep _ _ _ _ tailL => l3r42FoldRootSound later selected slot (S siteL) siteR current tailL alignedR
      (trans (l3r42InternalHeadFrame edge alignedL notRoot selected) beforeL) beforeR
l3r42FoldRootSound (SkipRightInternal edge _ notRoot later) selected slot siteL siteR current alignedL alignedR beforeL beforeR =
  case alignedR of
    AlignedStep _ _ _ _ tailR => l3r42FoldRootSound later selected slot siteL (S siteR) current alignedL tailR
      beforeL (trans (l3r42InternalHeadFrame edge alignedR notRoot selected) beforeR)
l3r42FoldRootSound {name} {key} {world} {error} {value} {nameEq} {keyEq}
    (MatchExternalInput action edgeL restL _ edgeR restR _ exactL exactR later)
    selected slot siteL siteR current alignedL alignedR beforeL beforeR =
    l3r42FoldRootSound later selected (S slot) (S siteL) (S siteR)
      (l3r42ApplyRootEdit (MkL3R42RootBirthSlot slot siteL siteR)
        (l3r42ExternalRootEdit action (decEq @{nameEq} selected (actionOwner action))) current)
      (alignedTail edgeL restL alignedL) (alignedTail edgeR restR alignedR)
      (l3r42MatchedSlotReadback edgeL alignedL action exactL selected
        (decEq @{nameEq} selected (actionOwner action)) slot siteL siteR current beforeL)
      (l3r42MatchedSlotReadback edgeR alignedR action exactR selected
        (decEq @{nameEq} selected (actionOwner action)) slot siteL siteR current beforeR)
  where
    0 alignedTail : {first, middle, last : SystemState name key value world error} ->
      (head : Transition first middle) -> (rest : Transitions middle last) ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions head rest) ->
      AlignedTransitions name key world error value nameEq keyEq rest
    alignedTail _ _ (AlignedStep _ _ _ _ tail) = tail
