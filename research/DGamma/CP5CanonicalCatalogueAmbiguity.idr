module DGamma.CP5CanonicalCatalogueAmbiguity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5CanonicalLeafProtocol
import Decidable.Equality
import Data.Maybe
import Data.List.Elem

%default total
%unbound_implicits off

private
0 names : DecEq Nat
names = %search

private
0 keys : DecEq Bool
keys = %search

private
tagEmptySpec : CoeffectSpec Bool
tagEmptySpec = MkCoeffectSpec [] UniqueNil

private
leaf : Component Bool (const Unit) Unit Void
leaf = MkComponent tagEmptySpec tagEmptySpec []

private
identityYield : Nat -> StepEffect Bool (const Unit) Unit Void [] tagEmptySpec
identityYield tag = MkStepEffect (Just tag) (\_ => \state => Right (state, id)) laws
  where
    0 laws : {auto keyEq : DecEq Bool} -> (inputs : DepValues Bool (const Unit) []) ->
      (before, after : LocalState Bool (const Unit) Unit tagEmptySpec) ->
      (undo : LocalState Bool (const Unit) Unit tagEmptySpec -> LocalState Bool (const Unit) Unit tagEmptySpec) ->
      Right (before, id) = Right (after, undo) -> normalizeLocal tagEmptySpec before = before -> undo (normalizeLocal tagEmptySpec after) = before
    laws inputs before _ _ Refl normalized = normalized

private
parent : Component Bool (const Unit) Unit Void
parent = MkComponent tagEmptySpec tagEmptySpec [identityYield 0, identityYield 1]

private
protocol : RegistrationProtocol Bool (const Unit) Unit Void
protocol = leafRegistrationProtocol yields
  where
    yields : Nat -> Maybe (c : Component Bool (const Unit) Unit Void **
      (dependencies (componentDependencies c) = [], untaggedProgram (componentProgram c) = True))
    yields Z = Just (leaf ** (Refl, Refl))
    yields (S Z) = Just (leaf ** (Refl, Refl))
    yields _ = Nothing

private
start : SystemState Nat Bool (const Unit) Unit Void
start = MkSystemState () emptyContext

private
0 nextState : SystemState Nat Bool (const Unit) Unit Void -> Action Nat Bool (const Unit) Unit Void -> SystemState Nat Bool (const Unit) Unit Void
nextState cut label = maybe cut snd (checkedApplyAction @{names} @{keys} label cut)

private
0 registeredParent : SystemState Nat Bool (const Unit) Unit Void
registeredParent = nextState start (OInsert 0 Root parent)

private
0 earlyCut : SystemState Nat Bool (const Unit) Unit Void
earlyCut = nextState registeredParent (LBegin 0)

private
0 lateCut : SystemState Nat Bool (const Unit) Unit Void
lateCut = nextState earlyCut (LAdvance 0)

private
0 earlyYield : ParentRegistrationYield protocol names 0 leaf earlyCut
earlyYield = MkParentRegistrationYield _ Refl (identityYield 0) [identityYield 1] _ EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl

private
0 lateYield : ParentRegistrationYield protocol names 0 leaf lateCut
lateYield = MkParentRegistrationYield _ Refl (identityYield 1) [] _ EmptyView Refl (There Here) 0 1 Refl Refl 1 Refl Refl

||| The *same* component can genuinely be licensed at two different reached
||| cursor tags. Neither child component equality nor matching its parent-
||| local registration count is an equality of its allowed catalogue tags.
export
0 distinctNativeStageTags :
  (isJust (checkedApplyAction @{names} @{keys} (OInsert 0 Root parent) start) = True,
   isJust (checkedApplyAction @{names} @{keys} (LBegin 0) registeredParent) = True,
   isJust (checkedApplyAction @{names} @{keys} (LAdvance 0) earlyCut) = True,
   isJust (checkedApplyAction @{names} @{keys} (OInsert 1 (ChildOf 0) leaf) earlyCut) = True,
   isJust (checkedApplyAction @{names} @{keys} (OInsert 1 (ChildOf 0) leaf) lateCut) = True,
   Not (yieldTag earlyYield = yieldTag lateYield))
distinctNativeStageTags = (Refl, Refl, Refl, Refl, Refl, \Refl impossible)

private
0 singletonWrongEarly : Not (ActualTagApproved protocol names (OInsert 1 (ChildOf 0) leaf) {cut = earlyCut}
  [MkCatalogEntry 1 Refl] earlyYield)
singletonWrongEarly (There none) = void (uninhabited none)

private
0 singletonWrongLate : Not (ActualTagApproved protocol names (OInsert 1 (ChildOf 0) leaf) {cut = lateCut}
  [MkCatalogEntry 0 Refl] lateYield)
singletonWrongLate (There none) = void (uninhabited none)

||| Overwriting bilateral permits with either projection's singleton can
||| reject a truly licensed native stage. Authenticated tag sets are part of
||| the fixed finite verifier input, not a consequence of component equality.
export
0 singletonReferenceLosesOtherStage :
  ( ActualTagApproved protocol names (OInsert 1 (ChildOf 0) leaf) {cut = earlyCut}
      [MkCatalogEntry 0 Refl, MkCatalogEntry 1 Refl] earlyYield,
    ActualTagApproved protocol names (OInsert 1 (ChildOf 0) leaf) {cut = lateCut}
      [MkCatalogEntry 0 Refl, MkCatalogEntry 1 Refl] lateYield,
    Not (ActualTagApproved protocol names (OInsert 1 (ChildOf 0) leaf) {cut = earlyCut}
      [MkCatalogEntry 1 Refl] earlyYield),
    Not (ActualTagApproved protocol names (OInsert 1 (ChildOf 0) leaf) {cut = lateCut}
      [MkCatalogEntry 0 Refl] lateYield) )
singletonReferenceLosesOtherStage = (Here, There Here, singletonWrongEarly, singletonWrongLate)
