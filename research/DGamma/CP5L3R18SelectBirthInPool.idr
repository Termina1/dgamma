module DGamma.CP5L3R18SelectBirthInPool

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18AnchorFailure
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18PoolMatch
import DGamma.CP5L3R18ResolveAncestry
import Decidable.Equality

%default total
%unbound_implicits off

||| Compare only external anchors and the (slot, tag, resolved activation)
||| ancestry. Never compare final cells, and never identify two physical
||| Begin ordinals just because their numbers agree across traces. Do not
||| report uniqueness if any pool member's ancestry could not be resolved.
public export
l3r18SelectBirthInPool :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {originL : L3R15Cursor nameEq keyEq opsL endL} ->
  {originR : L3R15Cursor nameEq keyEq opsR endR} ->
  DecEq Nat -> DecEq (Nat, Nat, List (Nat, Nat, Nat)) ->
  List (Nat, Nat, Nat, Nat) -> List (Nat, Nat, Nat, Nat) ->
  L3R18BirthCandidate protocol originL -> List (L3R18BirthCandidate protocol originR) ->
  Either L3R18AnchorFailure (L3R18PoolMatch (L3R18BirthCandidate protocol originR))
l3r18SelectBirthInPool {protocol} {originR} natEq shapeEq leftLedger rightLedger query pool =
  case l3r18ResolveAncestry natEq leftLedger (localAncestry query) of
    Left failure => Left failure
    Right wanted => case matching (externalRoot query, externalSlot query, wanted) pool of
      Left failure => Left failure
      Right [] => Right L3R18Unmatched
      Right [one] => Right (L3R18OnlyInPool one)
      Right (first :: second :: rest) => Right (L3R18Ambiguous first second rest)
  where
    matching : (Nat, Nat, List (Nat, Nat, Nat)) -> List (L3R18BirthCandidate protocol originR) ->
      Either L3R18AnchorFailure (List (L3R18BirthCandidate protocol originR))
    matching _ [] = Right []
    matching wanted (row :: rest) = case l3r18ResolveAncestry natEq rightLedger (localAncestry row) of
      Left failure => Left failure
      Right resolved => case matching wanted rest of
        Left failure => Left failure
        Right later => case decEq @{shapeEq} wanted (externalRoot row, externalSlot row, resolved) of
          Yes _ => Right (row :: later)
          No _ => Right later
