module DGamma.CP5O19StableAlignmentSpike

import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The ordered projection forgets free actors, not the relative order of
||| bearing actors. The actual external action word is a different invariant.
public export
bearingOrder : {a : Type} -> (a -> Bool) -> List a -> List a
bearingOrder marked [] = []
bearingOrder marked (x :: xs) = if marked x then x :: bearingOrder marked xs else bearingOrder marked xs
