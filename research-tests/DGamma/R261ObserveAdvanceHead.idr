module DGamma.R261ObserveAdvanceHead

import DGamma.Calculus
import DGamma.R259DecideRule
import DGamma.R261AdvanceHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect action and rule on the very same checked transition. In
||| particular a Divert/Raise tagged LAdvance is not an Iter or Finish.
public export
0 r261ObserveAdvanceHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, next : SystemState name key value world error} -> (edge : Transition first next) ->
  R261AdvanceHead owner edge
r261ObserveAdvanceHead {name} {key} {world} {error} {value} nameEq owner edge =
  consume (transitionAction edge) Refl
  where
    0 advanceActor : Action name key value world error -> Maybe name
    advanceActor (LAdvance actor) = Just actor
    advanceActor _ = Nothing

    0 classifyRule : transitionAction edge = LAdvance owner -> R261AdvanceHead owner edge
    classifyRule request = case r259DecideRule (transitionTag edge) LIterTag of
      Yes rule => R261HeadIter request rule
      No notIter => case r259DecideRule (transitionTag edge) LFinishTag of
        Yes rule => R261HeadFinish request rule
        No notFinish => R261HeadStop (\(_, rule) => either notIter notFinish rule)

    0 consume : (action : Action name key value world error) -> transitionAction edge = action ->
      R261AdvanceHead owner edge
    consume (LAdvance actor) exact = case decEq @{nameEq} actor owner of
      Yes same => classifyRule (trans exact (cong LAdvance same))
      No distinct => R261HeadStop (\(request, _) => distinct
        (case cong advanceActor (trans (sym exact) request) of Refl => Refl))
    consume (LBegin _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
    consume (LDivert _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
    consume (LLeave _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
    consume (LUnload _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
    consume (OInsert _ _ _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
    consume (ORetire _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
    consume (ORemove _) exact = R261HeadStop (\(request, _) => case trans (sym exact) request of Refl impossible)
