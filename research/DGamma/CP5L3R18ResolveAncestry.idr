module DGamma.CP5L3R18ResolveAncestry

import DGamma.CP5L3R18AnchorFailure
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret each native activation using a provisional per-tape ledger:
||| (parent raw, parent birth, Begin, shared class). Actual correspondence of
||| classes across tapes is an upstream obligation. A class used by this
||| path must have exactly one ledger entry on its own tape. Repeated Begin
||| episodes are distinguished by their native Begin even for the same birth.
public export
l3r18ResolveAncestry : (natEq : DecEq Nat) -> List (Nat, Nat, Nat, Nat) ->
  List (Nat, Nat, Nat, Nat, Nat) -> Either L3R18AnchorFailure (List (Nat, Nat, Nat))
l3r18ResolveAncestry _ _ [] = Right []
l3r18ResolveAncestry natEq ledger ((slot, tag, parent, born, opening) :: ancestry) =
  case filter localMatch ledger of
    [] => Left (L3R18MissingAnchor parent born opening)
    [(_, _, _, label)] => case filter (labelMatch label) ledger of
      [_] => case l3r18ResolveAncestry natEq ledger ancestry of
        Left failure => Left failure
        Right rest => Right ((slot, tag, label) :: rest)
      _ => Left (L3R18SharedClassCollision label)
    _ => Left (L3R18DuplicateAnchor parent born opening)
  where
    equal : Nat -> Nat -> Bool
    equal left right = case decEq @{natEq} left right of
      Yes _ => True
      No _ => False

    localMatch : (Nat, Nat, Nat, Nat) -> Bool
    localMatch (owner, birth, begin, _) = equal owner parent && equal birth born && equal begin opening

    labelMatch : Nat -> (Nat, Nat, Nat, Nat) -> Bool
    labelMatch wanted (_, _, _, label) = equal wanted label
