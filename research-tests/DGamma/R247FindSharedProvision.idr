module DGamma.R247FindSharedProvision

import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect declarations on both actual components. Returning Just owns
||| both membership proofs, rather than borrowing a key from the source.
public export
r247FindSharedProvision :
  {key : Type} -> (keyEq : DecEq key) -> (left, right : List key) ->
  Maybe (shared : key ** (Elem shared left, Elem shared right))
r247FindSharedProvision keyEq [] right = Nothing
r247FindSharedProvision keyEq (head :: rest) right = case isElem @{keyEq} head right of
  Yes there => Just (head ** (Here, there))
  No _ => case r247FindSharedProvision keyEq rest right of
    Nothing => Nothing
    Just (shared ** (leftMember, rightMember)) => Just (shared ** (There leftMember, rightMember))
