module DGamma.R279OwnedPaperAdvance

import DGamma.Calculus
import DGamma.CP5O19ExpandedCartesianSpike

%default total
%unbound_implicits off

||| Once Begin is ruled out at this cut, the owned label gives exactly the
||| advance action and one of the two rules required by the left selector.
public export
0 r279OwnedPaperAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {action : Action name key value world error} -> {tag : RuleTag} ->
  O19OwnedPaperLabel owner action tag -> Not (action = LBegin owner) ->
  (action = LAdvance owner, Either (tag = LIterTag) (tag = LFinishTag))
r279OwnedPaperAdvance OwnedBeginLabel noBegin = void (noBegin Refl)
r279OwnedPaperAdvance OwnedIterLabel noBegin = (Refl, Left Refl)
r279OwnedPaperAdvance OwnedFinishLabel noBegin = (Refl, Right Refl)
