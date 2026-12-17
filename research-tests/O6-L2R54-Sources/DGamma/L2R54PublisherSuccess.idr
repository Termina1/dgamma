module DGamma.L2R54PublisherSuccess

import Data.DPair
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| The literal successful result of the fixed False publisher callback.
||| The inverse is the one returned for the captured input table, and it
||| restores that table even when its later local argument carries another.
public export
0 publisherFalseSuccess :
  (prior : OwnedTable Bool (\_ => Unit) (publisherSpec False)) ->
  (next : LocalState Bool (\_ => Unit) Unit (publisherSpec False) **
   undo : (LocalState Bool (\_ => Unit) Unit (publisherSpec False) ->
           LocalState Bool (\_ => Unit) Unit (publisherSpec False)) **
    (runStepEffect (publishingStep False) NoDepValues (MkLocalState () prior) = Right (next, undo),
     lookupBinding @{the (DecEq Bool) %search} False (ownedValues (localTable next)) = Just (),
     (later : OwnedTable Bool (\_ => Unit) (publisherSpec False)) ->
       localTable (undo (MkLocalState () later)) = prior))
publisherFalseSuccess prior =
  observe (runStepEffect (publishingStep False) NoDepValues (MkLocalState () prior)) Refl
    (publisherTableHasKey False, \later => Refl)
  where
    Local : Type
    Local = LocalState Bool (\_ => Unit) Unit (publisherSpec False)

    Outcome : Type
    Outcome = Either String (Local, Local -> Local)

    Readback : Outcome -> Type
    Readback (Left _) = Void
    Readback (Right (next, undo)) =
      (lookupBinding @{the (DecEq Bool) %search} False (ownedValues (localTable next)) = Just (),
       (later : OwnedTable Bool (\_ => Unit) (publisherSpec False)) ->
         localTable (undo (MkLocalState () later)) = prior)

    0 observe : (outcome : Outcome) ->
      (0 ran : runStepEffect (publishingStep False) NoDepValues (MkLocalState () prior) = outcome) ->
      (0 readback : Readback outcome) ->
      (next : Local ** undo : (Local -> Local) **
        (runStepEffect (publishingStep False) NoDepValues (MkLocalState () prior) = Right (next, undo),
         lookupBinding @{the (DecEq Bool) %search} False (ownedValues (localTable next)) = Just (),
         (later : OwnedTable Bool (\_ => Unit) (publisherSpec False)) ->
           localTable (undo (MkLocalState () later)) = prior))
    observe (Left _) _ readback = void readback
    observe (Right (next, undo)) ran (installed, restored) =
      (next ** undo ** (ran, installed, restored))
