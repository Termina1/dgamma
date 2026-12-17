module DGamma.CP5L3R16MatchedInactiveControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R16MatchedParentNames

%default total
%unbound_implicits off

||| Sufficient ordinary control for two observed clean inactive generated
||| rows. History supplies component equality. The caller still owes origin
||| to endpoint linkage, current parent coupling and equal retire bits.
public export
0 l3r16MatchedInactiveControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {historical : RegistrationGenerationBijection name} -> (raw : NameBijection name) ->
  {left, right : RegistrationEvent name key world error value} ->
  (matched : RegistrationEventMatch historical left right) ->
  eventParent left = generationName (activationParentGeneration (leftMatchedActivation matched)) ->
  eventParent right = generationName (activationParentGeneration (rightMatchedActivation matched)) ->
  renameForward raw (generationName (activationParentGeneration (leftMatchedActivation matched))) =
    generationName (generationForward historical (activationParentGeneration (leftMatchedActivation matched))) ->
  (leftRetired, rightRetired : Bool) -> leftRetired = rightRetired ->
  (leftTable : OwnedTable key value (componentProvisions (eventComponent left))) ->
  (rightTable : OwnedTable key value (componentProvisions (eventComponent right))) ->
  FiberRelatedBy raw
    (MkFiber (eventComponent left) (ChildOf (eventParent left)) leftRetired leftTable (Inactive Nothing))
    (MkFiber (eventComponent right) (ChildOf (eventParent right)) rightRetired rightTable (Inactive Nothing))
l3r16MatchedInactiveControls raw {left} {right} matched source target current markedL markedR retiredSame leftTable rightTable =
  build (eventComponent left) (eventComponent right) leftTable rightTable (matchedComponent matched)
  where
    0 build : (first, second : Component key value world error) ->
      (tableL : OwnedTable key value (componentProvisions first)) ->
      (tableR : OwnedTable key value (componentProvisions second)) -> first = second ->
      FiberRelatedBy raw
        (MkFiber first (ChildOf (eventParent left)) markedL tableL (Inactive Nothing))
        (MkFiber second (ChildOf (eventParent right)) markedR tableR (Inactive Nothing))
    build first _ tableL tableR Refl = RenamedFibers (ChildOf (eventParent left)) (ChildOf (eventParent right))
      markedL markedR tableL tableR (Inactive Nothing) (Inactive Nothing)
      (l3r16MatchedParentNames {raw} matched source target current) retiredSame (RenamedInactive Refl)
