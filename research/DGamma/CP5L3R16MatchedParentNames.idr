module DGamma.CP5L3R16MatchedParentNames

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Historical parent-generation equality supplies the final equality of
||| raw parent references only after authenticating the parent names at
||| those stamps and coupling the current name map to the live parent image.
public export
0 l3r16MatchedParentNames :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {historical : RegistrationGenerationBijection name} -> {raw : NameBijection name} ->
  {left, right : RegistrationEvent name key world error value} ->
  (matched : RegistrationEventMatch historical left right) ->
  eventParent left = generationName (activationParentGeneration (leftMatchedActivation matched)) ->
  eventParent right = generationName (activationParentGeneration (rightMatchedActivation matched)) ->
  renameForward raw (generationName (activationParentGeneration (leftMatchedActivation matched))) =
    generationName (generationForward historical (activationParentGeneration (leftMatchedActivation matched))) ->
  ParentRelatedBy raw (ChildOf (eventParent left)) (ChildOf (eventParent right))
l3r16MatchedParentNames {raw} matched source target current = ChildrenRelated
  (trans (cong (renameForward raw) source)
    (trans current (trans (cong generationName (matchedParentGeneration matched)) (sym target))))
