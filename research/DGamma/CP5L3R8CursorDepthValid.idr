module DGamma.CP5L3R8CursorDepthValid

import Data.List

%default total
%unbound_implicits off

||| While Reloading, the cursor must be exactly the suffix after the native
||| number of consumed heads. When not Reloading the count is unobservable.
public export
0 L3R8CursorDepthValid : Nat -> Maybe (List (Maybe Nat), List (Maybe Nat)) -> Type
L3R8CursorDepthValid _ Nothing = ()
L3R8CursorDepthValid depth (Just (fullWord, remaining)) = drop depth fullWord = remaining
