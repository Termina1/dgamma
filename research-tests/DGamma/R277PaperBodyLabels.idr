module DGamma.R277PaperBodyLabels

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.R261AdvanceHead
import DGamma.R261ObserveAdvanceHead

%default total
%unbound_implicits off

||| Inspect every edge of the literal body. The negative branch retains a
||| native member that admits neither of the two allowed advance rules.
public export
0 r277PaperBodyLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> (body : Transitions first last) ->
  Either
    (a : SystemState name key value world error **
     b : SystemState name key value world error **
     edge : Transition a b **
     (OccursIn edge body,
      Not (transitionAction edge = LAdvance owner,
        Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag))))
    ({a, b : SystemState name key value world error} -> (edge : Transition a b) ->
      OccursIn edge body -> O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge))
r277PaperBodyLabels nameEq owner NoTransitions = Right (\edge, there => case there of _ impossible)
r277PaperBodyLabels nameEq owner (MoreTransitions head rest) =
  case r261ObserveAdvanceHead nameEq owner head of
    R261HeadStop refused => Left (_ ** _ ** head ** (OccursHere, refused))
    R261HeadIter request rule => extend (replace {p = O19OwnedPaperLabel owner (transitionAction head)} (sym rule)
      (replace {p = \action => O19OwnedPaperLabel owner action LIterTag} (sym request) OwnedIterLabel))
    R261HeadFinish request rule => extend (replace {p = O19OwnedPaperLabel owner (transitionAction head)} (sym rule)
      (replace {p = \action => O19OwnedPaperLabel owner action LFinishTag} (sym request) OwnedFinishLabel))
  where
    0 extend : O19OwnedPaperLabel owner (transitionAction head) (transitionTag head) ->
      Either
        (a : SystemState name key value world error **
         b : SystemState name key value world error **
         edge : Transition a b **
         (OccursIn edge (MoreTransitions head rest),
          Not (transitionAction edge = LAdvance owner,
            Either (transitionTag edge = LIterTag) (transitionTag edge = LFinishTag))))
        ({a, b : SystemState name key value world error} -> (edge : Transition a b) ->
          OccursIn edge (MoreTransitions head rest) -> O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge))
    extend label = case r277PaperBodyLabels nameEq owner rest of
      Left (a ** b ** edge ** (there, refused)) => Left (a ** b ** edge ** (OccursLater there, refused))
      Right inspect => Right (prepend label inspect)
      where
        0 prepend : O19OwnedPaperLabel owner (transitionAction head) (transitionTag head) ->
          ({a, b : SystemState name key value world error} -> (edge : Transition a b) ->
            OccursIn edge rest -> O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge)) ->
          {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
          OccursIn edge (MoreTransitions head rest) -> O19OwnedPaperLabel owner (transitionAction edge) (transitionTag edge)
        prepend first inspect _ OccursHere = first
        prepend first inspect edge (OccursLater there) = inspect edge there
