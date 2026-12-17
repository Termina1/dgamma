module DGamma.CP5L3R45QuietLifeNecessary

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45ClosedLife
import DGamma.CP5L3R45QuietLifeFields
import DGamma.Metatheory
import Data.Maybe

%default total
%unbound_implicits off

||| Necessity of the three observations on two already classified rows.
||| The lifecycle constructor is evidence only in this implication. A mixed
||| pair has no constructor, and the inactive pair's two reads are vacuous.
public export
0 l3r45QuietLifeNecessary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} -> {raw : NameBijection name} ->
  {lifeL, lifeR : Lifecycle key value world error name deps provision} ->
  {targetL, targetR : Maybe (View name deps)} ->
  L3R45ClosedLife lifeL targetL -> L3R45ClosedLife lifeR targetR ->
  LifecycleRelatedBy raw lifeL lifeR -> L3R45QuietLifeFields raw lifeL lifeR targetL targetR
l3r45QuietLifeNecessary QuietClean QuietClean (RenamedInactive _) = MkL3R45QuietLifeFields Refl noView noActive
  where
    0 noView : (left, right : View name deps) -> Nothing = Just left -> Nothing = Just right -> ViewRelatedBy raw left right
    noView _ _ absent _ = void (nothingIsNotJust absent)

    0 noActive : (left, right : LocalState key value world provision -> LocalState key value world provision) ->
      (leftView, rightView : View name deps) ->
      Inactive {error} Nothing = Active left leftView -> Inactive {error} Nothing = Active right rightView ->
      AccumulatorRelated left right
    noActive _ _ _ _ Refl _ impossible
l3r45QuietLifeNecessary (QuietActive undoL viewL) (QuietActive undoR viewR) (RenamedActive undos views) =
  MkL3R45QuietLifeFields Refl readView readUndo
  where
    0 readView : (left, right : View name deps) -> Just viewL = Just left -> Just viewR = Just right -> ViewRelatedBy raw left right
    readView _ _ Refl Refl = views

    0 readUndo : (left, right : LocalState key value world provision -> LocalState key value world provision) ->
      (leftView, rightView : View name deps) ->
      Active {error} undoL viewL = Active left leftView -> Active {error} undoR viewR = Active right rightView ->
      AccumulatorRelated left right
    readUndo _ _ _ _ Refl Refl = undos
