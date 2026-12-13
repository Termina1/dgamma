module DGamma.L2R56TrueCallback

import Data.DPair
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| The literal successful result of the fixed True publisher callback.
||| The inverse is the one returned for the captured input table, and it
||| restores that table even when its later local argument carries another.
public export
0 publisherTrueSuccess :
  (prior : OwnedTable Bool (\_ => Unit) (publisherSpec True)) ->
  (next : LocalState Bool (\_ => Unit) Unit (publisherSpec True) **
   undo : (LocalState Bool (\_ => Unit) Unit (publisherSpec True) ->
           LocalState Bool (\_ => Unit) Unit (publisherSpec True)) **
    (runStepEffect (publishingStep True) NoDepValues (MkLocalState () prior) = Right (next, undo),
     lookupBinding @{the (DecEq Bool) %search} True (ownedValues (localTable next)) = Just (),
     (later : OwnedTable Bool (\_ => Unit) (publisherSpec True)) ->
       localTable (undo (MkLocalState () later)) = prior))
publisherTrueSuccess prior =
  observe (runStepEffect (publishingStep True) NoDepValues (MkLocalState () prior)) Refl
    (publisherTableHasKey True, \later => Refl)
  where
    Local : Type
    Local = LocalState Bool (\_ => Unit) Unit (publisherSpec True)

    Outcome : Type
    Outcome = Either String (Local, Local -> Local)

    Readback : Outcome -> Type
    Readback (Left _) = Void
    Readback (Right (next, undo)) =
      (lookupBinding @{the (DecEq Bool) %search} True (ownedValues (localTable next)) = Just (),
       (later : OwnedTable Bool (\_ => Unit) (publisherSpec True)) ->
         localTable (undo (MkLocalState () later)) = prior)

    0 observe : (outcome : Outcome) ->
      (0 ran : runStepEffect (publishingStep True) NoDepValues (MkLocalState () prior) = outcome) ->
      (0 readback : Readback outcome) ->
      (next : Local ** undo : (Local -> Local) **
        (runStepEffect (publishingStep True) NoDepValues (MkLocalState () prior) = Right (next, undo),
         lookupBinding @{the (DecEq Bool) %search} True (ownedValues (localTable next)) = Just (),
         (later : OwnedTable Bool (\_ => Unit) (publisherSpec True)) ->
           localTable (undo (MkLocalState () later)) = prior))
    observe (Left _) _ readback = void readback
    observe (Right (next, undo)) ran (installed, restored) =
      (next ** undo ** (ran, installed, restored))
