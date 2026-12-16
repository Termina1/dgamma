module DGamma.CP5L3R42MatchedSlotReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R42ApplyRootEdit
import DGamma.CP5L3R42ExternalRootEdit
import DGamma.CP5L3R42ForgetRootSlot
import DGamma.CP5L3R42MatchedHeadRootEdit
import DGamma.CP5L3R42ProjectSlotEdit
import DGamma.CP5L3R42RootBirthSlot
import DGamma.CP5L3R42RootProjection
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Advance one side's actual projected lookup through the shared slot edit.
public export
0 l3r42MatchedSlotReadback :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {before, afterState, end : SystemState name key value world error} ->
  (edge : Transition before afterState) -> {rest : Transitions afterState end} ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  (action : Action name key value world error) -> transitionAction edge = action ->
  (selected : name) -> (own : Dec (selected = actionOwner action)) ->
  (slot, siteL, siteR : Nat) -> (current : Maybe (L3R42RootBirthSlot (Component key value world error), Bool)) ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry before)) = l3r42ForgetRootSlot current ->
  l3r42RootProjection (lookupFiber {name} {key} {value} {world} {error} @{nameEq} selected (registry afterState)) =
  l3r42ForgetRootSlot (l3r42ApplyRootEdit (MkL3R42RootBirthSlot slot siteL siteR) (l3r42ExternalRootEdit action own) current)
l3r42MatchedSlotReadback edge aligned action exact selected own slot siteL siteR current prior =
  trans (l3r42MatchedHeadRootEdit edge aligned action exact selected own)
    (trans (cong (l3r42ApplyRootEdit id (l3r42ExternalRootEdit action own)) prior)
      (l3r42ProjectSlotEdit slot siteL siteR (l3r42ExternalRootEdit action own) current))
