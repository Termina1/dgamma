module DGamma.CP5CanonicalScopeOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native guards reading presence of an actual name. In particular an
||| insertion under `ChildOf p` requires p, not just freshness of the child.
public export
data RequiresResident : {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> Type where
  NeedsParent : {name, key, world, error : Type} -> {value : key -> Type} ->
    {child, parent : name} -> {component : Component key value world error} ->
    RequiresResident parent (OInsert child (ChildOf parent) component)
  NeedsRetireTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (ORetire actor)
  NeedsRemoveTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (ORemove actor)
  NeedsBeginTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (LBegin actor)
  NeedsAdvanceTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (LAdvance actor)
  NeedsDivertTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (LDivert actor)
  NeedsLeaveTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (LLeave actor)
  NeedsUnloadTarget : {name, key, world, error : Type} -> {value : key -> Type} -> {actor : name} ->
    RequiresResident {key} {world} {error} {value} actor (LUnload actor)

private
0 absentRaw : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (before : SystemState name key value world error) -> (action : Action name key value world error) ->
  RequiresResident selected action -> lookupFiber {key} {value} {world} {error} @{nameEq} selected (registry before) = Nothing ->
  applyAction @{nameEq} @{keyEq} action before = Nothing
absentRaw nameEq keyEq selected before (OInsert _ (ChildOf selected) _) NeedsParent none = rewrite none in Refl
absentRaw nameEq keyEq selected before (ORetire selected) NeedsRetireTarget none = rewrite none in Refl
absentRaw nameEq keyEq selected before (ORemove selected) NeedsRemoveTarget none = rewrite none in Refl
absentRaw nameEq keyEq selected before (LBegin selected) NeedsBeginTarget none = rewrite none in Refl
absentRaw nameEq keyEq selected before (LAdvance selected) NeedsAdvanceTarget none = rewrite none in Refl
absentRaw nameEq keyEq selected before (LDivert selected) NeedsDivertTarget none = rewrite none in Refl
absentRaw nameEq keyEq selected before (LLeave selected) NeedsLeaveTarget none = rewrite none in Refl
absentRaw nameEq keyEq selected before (LUnload selected) NeedsUnloadTarget none = rewrite none in Refl

export
0 absentBlocksUse : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (selected : name) ->
  (before, after : SystemState name key value world error) -> (action : Action name key value world error) ->
  (tag : RuleTag) -> RequiresResident selected action ->
  lookupFiber {key} {value} {world} {error} @{nameEq} selected (registry before) = Nothing ->
  Not (checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, after))
absentBlocksUse nameEq keyEq selected before after action tag required none fires =
  nothingIsNotJust (trans (sym (absentRaw nameEq keyEq selected before action required none))
    (checkedActionProjects nameEq keyEq action before after tag fires))

||| A scoped event cannot be advanced across an adjacent boundary where its
||| required name is absent, regardless of independence of their effects.
export
0 noScopeAcrossAbsent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, cut, lastState : SystemState name key value world error} ->
  (left : Transition first cut) -> (right : Transition cut lastState) ->
  RequiresResident actor (transitionAction right) -> lookupFiber {key} {value} {world} {error} @{nameEq} actor (registry first) = Nothing ->
  Not (LocalRelationalDiamond name key world error value nameEq keyEq left right)
noScopeAcrossAbsent {first} nameEq keyEq actor left right required none diamond =
  reject (movedRight diamond) (movedRightAction diamond)
  where
    0 reject : {after : SystemState name key value world error} ->
      (step : Transition first after) -> transitionAction step = transitionAction right -> Void
    reject {after} (Fired ne ke action tag checked) label = absentBlocksUse ne ke actor first after action tag
      (replace {p = RequiresResident actor} (sym label) required)
      (trans (lookupFiberDecEqCoherent ne nameEq actor (registry first)) none) checked

private
0 ownBirthOrUse : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) ->
  Either (parent : Parent name ** component : Component key value world error **
    action = OInsert (actionOwner action) parent component)
    (RequiresResident (actionOwner action) action)
ownBirthOrUse (OInsert _ parent component) = Left (parent ** component ** Refl)
ownBirthOrUse (ORetire _) = Right NeedsRetireTarget
ownBirthOrUse (ORemove _) = Right NeedsRemoveTarget
ownBirthOrUse (LBegin _) = Right NeedsBeginTarget
ownBirthOrUse (LAdvance _) = Right NeedsAdvanceTarget
ownBirthOrUse (LDivert _) = Right NeedsDivertTarget
ownBirthOrUse (LLeave _) = Right NeedsLeaveTarget
ownBirthOrUse (LUnload _) = Right NeedsUnloadTarget

public export
data FirstScopeBirth : {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) -> (actor : name) ->
  {first, end : SystemState name key value world error} -> Transitions first end -> Type where
  ScopeBirthHere : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {actor : name} -> {first, cut, end : SystemState name key value world error} ->
    (step : Transition first cut) -> (rest : Transitions cut end) ->
    (0 absent : lookupFiber {key} {value} {world} {error} @{nameEq} actor (registry first) = Nothing) ->
    (parent : Parent name) -> (component : Component key value world error) ->
    (0 inserted : transitionAction step = OInsert actor parent component) ->
    FirstScopeBirth nameEq actor (MoreTransitions step rest)
  ScopeBirthLater : {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {actor : name} -> {first, cut, end : SystemState name key value world error} ->
    (step : Transition first cut) -> (rest : Transitions cut end) ->
    (0 absent : lookupFiber {key} {value} {world} {error} @{nameEq} actor (registry first) = Nothing) ->
    FirstScopeBirth nameEq actor rest -> FirstScopeBirth nameEq actor (MoreTransitions step rest)

||| Scope is derived from actual guards. Starting before a name exists, any
||| later checked use (generated control, child registration or lifecycle)
||| has an authentic earlier insertion, with absence at each prior cut.
export
0 scopeBirthBeforeUse : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, useAt, after : SystemState name key value world error} ->
  (prior : Transitions first useAt) -> AlignedTransitions name key world error value nameEq keyEq prior ->
  lookupFiber {key} {value} {world} {error} @{nameEq} actor (registry first) = Nothing ->
  (action : Action name key value world error) -> (tag : RuleTag) -> RequiresResident actor action ->
  checkedApplyAction @{nameEq} @{keyEq} action useAt = Just (tag, after) -> FirstScopeBirth nameEq actor prior
scopeBirthBeforeUse {useAt} {after} nameEq keyEq actor NoTransitions AlignedEnd absent action tag required fires =
  void (absentBlocksUse nameEq keyEq actor useAt after action tag required absent fires)
scopeBirthBeforeUse {first} nameEq keyEq actor (MoreTransitions {middle} (Fired nameEq keyEq earlier earlyTag checked) rest)
  (AlignedStep earlier earlyTag checked rest aligned) absent action tag required fires =
    case decEq @{nameEq} (actionOwner earlier) actor of
      Yes same => case ownBirthOrUse earlier of
        Left (parent ** component ** born) => ScopeBirthHere (Fired nameEq keyEq earlier earlyTag checked) rest absent parent component
          (trans born (cong (\n => OInsert n parent component) same))
        Right needs => void (absentBlocksUse nameEq keyEq actor first middle earlier earlyTag
          (replace {p = \n => RequiresResident n earlier} same needs) absent checked)
      No distinct => ScopeBirthLater (Fired nameEq keyEq earlier earlyTag checked) rest absent
        (scopeBirthBeforeUse nameEq keyEq actor rest aligned
          (trans (systemLocalUpdateForeign nameEq actor (actionOwner earlier) (\eq => distinct (sym eq)) first middle
            (applyActionLocalUpdate nameEq keyEq earlier first middle earlyTag
              (checkedActionProjects nameEq keyEq earlier first middle earlyTag checked))) absent)
          action tag required fires)
