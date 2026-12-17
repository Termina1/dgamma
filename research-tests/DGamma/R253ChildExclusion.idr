module DGamma.R253ChildExclusion

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Native no-child spine from exclusion of every actual located child
||| on that same segment. Root registration does not violate this guard.
public export
0 r253ChildExclusion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (child : name) -> {initial, final : SystemState name key value world error} ->
  (body : Transitions initial final) ->
  ((parent : name) -> (component : Component key value world error) ->
    Not (LocatedActionOccurrence (OInsert child (ChildOf parent) component) body)) -> NoGeneratedChild child body
r253ChildExclusion child NoTransitions absent = NoGeneratedChildEnd
r253ChildExclusion {name} {key} {world} {error} {value} child (MoreTransitions edge rest) absent = NoGeneratedChildStep edge rest
  (\parent, payload, claimed => absent parent payload (MkLocatedActionOccurrence _ _ NoTransitions edge rest claimed Refl))
  (r253ChildExclusion child rest (\parent, payload, hit => absent parent payload (prepend edge hit)))
  where
    0 prepend : {x, y, z : SystemState name key value world error} ->
      {tail : Transitions y z} -> {action : Action name key value world error} ->
      (head : Transition x y) -> LocatedActionOccurrence action tail -> LocatedActionOccurrence action (MoreTransitions head tail)
    prepend head (MkLocatedActionOccurrence before afterState earlier fired later read split) =
      MkLocatedActionOccurrence before afterState (MoreTransitions head earlier) fired later read (cong (MoreTransitions head) split)
