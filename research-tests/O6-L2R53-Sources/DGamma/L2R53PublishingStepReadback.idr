module DGamma.L2R53PublishingStepReadback

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| Read the callback's actual outcome, rather than a declared table alone.
||| It publishes the declared key, and the returned undo restores the input
||| table even when its later local argument carries another legal table.
||| This is a local observation, not an actual lifecycle Finish witness.
public export
0 publisherCallbackReadback : (key : Bool) ->
  (prior, later : OwnedTable Bool (\_ => Unit) (publisherSpec key)) ->
  case runStepEffect (publishingStep key) NoDepValues (MkLocalState () prior) of
    Left _ => Void
    Right (next, undo) =>
      (lookupBinding @{the (DecEq Bool) %search} key (ownedValues (localTable next)) = Just (),
       localTable (undo (MkLocalState () later)) = prior,
       registrationYieldTag (publishingStep key) = Nothing)
publisherCallbackReadback key prior later = (publisherTableHasKey key, Refl, Refl)
