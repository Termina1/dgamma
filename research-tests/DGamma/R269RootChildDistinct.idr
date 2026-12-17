module DGamma.R269RootChildDistinct

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5UniqueRawNameInsertions

%default total
%unbound_implicits off

||| Distinctness follows from the actual root and child births on this
||| tape, not from any assumed order or a supplied provision test.
public export
0 r269RootChildDistinct : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {root, child, owner : name} -> {payload, childPayload : Component key value world error} ->
  UniqueRawNameInsertions name key world error value nameEq keyEq tape ->
  LocatedActionOccurrence (OInsert root Root payload) tape ->
  LocatedActionOccurrence (OInsert child (ChildOf owner) childPayload) tape -> Not (root = child)
r269RootChildDistinct {root} {owner} {payload} {childPayload} unique rootHit childHit sameName = compare sameName childHit
  where
    0 parentOf : Action name key value world error -> Parent name
    parentOf (OInsert _ parent _) = parent
    parentOf _ = Root

    0 incompatible : Not (Root {name} = ChildOf owner)
    incompatible Refl impossible

    0 compare : {other : name} -> root = other -> LocatedActionOccurrence (OInsert other (ChildOf owner) childPayload) tape -> Void
    compare Refl otherHit = case o19SamePhysicalLabels
      (replace {p = \slot => O19PhysicalAt (locatedTransition rootHit) slot tape}
        (uniqueInsertionPosition unique root Root (ChildOf owner) payload childPayload rootHit otherHit) (o19LocatedPhysical rootHit))
      (o19LocatedPhysical otherHit) of
        (sameAction, _, _) => incompatible (cong parentOf (trans (sym (locatedAction rootHit)) (trans sameAction (locatedAction otherHit))))
