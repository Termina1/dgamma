module DGamma.L2R53Publisher

import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R16AnchorStates

%default total
%unbound_implicits off

||| Reuse the anchor's actual declaration, not just its observed key.
||| The new component will change the program, not the provision spec.
public export
publisherSpec : Bool -> CoeffectSpec Bool
publisherSpec key = componentProvisions (anchorComponent key)

||| The table is confined to the same singleton in the actual declaration.
public export
publisherTable : (key : Bool) -> OwnedTable Bool (\_ => Unit) (publisherSpec key)
publisherTable key = MkOwnedTable
  (MkCoeffectContext [Bind key ()] (UniqueCons (\member => uninhabited member) UniqueNil))
  (\candidate, present => present)

||| A successful no-registration step installs Unit at the declared key.
||| Its inverse restores the exact table captured by the actual step input.
public export
publishingStep : (key : Bool) -> StepEffect Bool (\_ => Unit) Unit String [] (publisherSpec key)
publishingStep key = MkStepEffect Nothing run witnessed
  where
  run : DepValues Bool (\_ => Unit) [] ->
    LocalState Bool (\_ => Unit) Unit (publisherSpec key) ->
    Either String
      (LocalState Bool (\_ => Unit) Unit (publisherSpec key),
       LocalState Bool (\_ => Unit) Unit (publisherSpec key) ->
       LocalState Bool (\_ => Unit) Unit (publisherSpec key))
  run NoDepValues (MkLocalState world prior) =
    Right (MkLocalState world (publisherTable key),
      \(MkLocalState later _) => MkLocalState later prior)

  0 witnessed : {auto keyEq : DecEq Bool} ->
    (capability : DepValues Bool (\_ => Unit) []) ->
    (before, after : LocalState Bool (\_ => Unit) Unit (publisherSpec key)) ->
    (undo : LocalState Bool (\_ => Unit) Unit (publisherSpec key) ->
       LocalState Bool (\_ => Unit) Unit (publisherSpec key)) ->
    run capability before = Right (after, undo) ->
    normalizeLocal (publisherSpec key) before = before ->
    undo (normalizeLocal (publisherSpec key) after) = before
  witnessed NoDepValues (MkLocalState world prior) after undo ran canonical =
    replace
      {p = \observed => case observed of
        Left _ => Unit
        Right (next, inverse) => inverse (normalizeLocal (publisherSpec key) next) =
          MkLocalState world prior}
      ran Refl

||| This is the new payload for each root insertion, not an old anchor cell.
public export
publishingRoot : Bool -> Component Bool (\_ => Unit) Unit String
publishingRoot key = MkComponent (MkCoeffectSpec [] UniqueNil)
  (publisherSpec key) [publishingStep key]

||| The installed value at the declared key is actually present.
public export
0 publisherTableHasKey : (key : Bool) ->
  lookupBinding @{the (DecEq Bool) %search} key (ownedValues (publisherTable key)) = Just ()
publisherTableHasKey False = Refl
publisherTableHasKey True = Refl
