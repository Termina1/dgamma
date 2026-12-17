module DGamma.R277RightLifecycleLabel

import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R259DecideRule

%default total
%unbound_implicits off

||| Inspect a right core lifecycle cell's own action and rule. Being a
||| core-owned lifecycle edge does not itself rule out Divert or Raise.
public export
0 r277RightLifecycleLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {before, afterState : SystemState name key value world error} -> (edge : Transition before afterState) ->
  Dec (O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge))
r277RightLifecycleLabel nameEq owner edge = observe (transitionAction edge) (transitionTag edge) Refl Refl
  where
    0 classify : (action : Action name key value world error) -> (tag : RuleTag) ->
      Dec (O19OwnedPaperLabel owner action tag)
    classify (LBegin actor) tag = case decEq @{nameEq} actor owner of
      No other => No (\label => case label of OwnedBeginLabel => other Refl)
      Yes Refl => case r259DecideRule tag LBeginTag of
        No other => No (\label => case label of OwnedBeginLabel => other Refl)
        Yes Refl => Yes OwnedBeginLabel
    classify (LAdvance actor) tag = case decEq @{nameEq} actor owner of
      No other => No (\label => case label of
        OwnedIterLabel => other Refl
        OwnedFinishLabel => other Refl)
      Yes Refl => case r259DecideRule tag LIterTag of
        Yes Refl => Yes OwnedIterLabel
        No noIter => case r259DecideRule tag LFinishTag of
          Yes Refl => Yes OwnedFinishLabel
          No noFinish => No (\label => case label of
            OwnedIterLabel => noIter Refl
            OwnedFinishLabel => noFinish Refl)
    classify (LDivert _) _ = No (\label => case label of _ impossible)
    classify (LLeave _) _ = No (\label => case label of _ impossible)
    classify (LUnload _) _ = No (\label => case label of _ impossible)
    classify (OInsert _ _ _) _ = No (\label => case label of _ impossible)
    classify (ORetire _) _ = No (\label => case label of _ impossible)
    classify (ORemove _) _ = No (\label => case label of _ impossible)

    0 observe : (action : Action name key value world error) -> (tag : RuleTag) ->
      transitionAction edge = action -> transitionTag edge = tag ->
      Dec (O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge))
    observe action tag request rule =
      replace {p = \a => Dec (O19OwnedPaperLabel owner a (transitionTag edge))} (sym request)
        (replace {p = \t => Dec (O19OwnedPaperLabel owner action t)} (sym rule) (classify action tag))
