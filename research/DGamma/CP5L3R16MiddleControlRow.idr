module DGamma.CP5L3R16MiddleControlRow

import DGamma.CP3
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat

%default total
%unbound_implicits off

||| Three strictly ordered members of the complete three-row domain must
||| send the middle occurrence to site 12, irrespective of stamp labels.
public export
0 l3r16MiddleControlRow :
  {a, b, c : RegistrationGeneration Nat} ->
  {first, middle, last : (Nat, Bool, RegistrationGeneration Nat)} ->
  Elem first [(11, False, a), (12, False, b), (13, False, c)] ->
  Elem middle [(11, False, a), (12, False, b), (13, False, c)] ->
  Elem last [(11, False, a), (12, False, b), (13, False, c)] ->
  LT (fst first) (fst middle) -> LT (fst middle) (fst last) -> middle = (12, False, b)
l3r16MiddleControlRow {a} {b} {c} first middle last before after =
  indexAll middle middleCases
    (transitive (LTESucc (indexAll first lowerBounds)) before)
    (transitive after (indexAll last upperBounds))
  where
    0 lowerBounds : All (\row => LTE 11 (fst row)) [(11, False, a), (12, False, b), (13, False, c)]
    lowerBounds = lteReflectsLTE 11 11 Refl :: lteReflectsLTE 11 12 Refl :: lteReflectsLTE 11 13 Refl :: []

    0 upperBounds : All (\row => LTE (fst row) 13) [(11, False, a), (12, False, b), (13, False, c)]
    upperBounds = lteReflectsLTE 11 13 Refl :: lteReflectsLTE 12 13 Refl :: lteReflectsLTE 13 13 Refl :: []

    0 middleCases : All (\row => LT 11 (fst row) -> LT (fst row) 13 -> row = (12, False, b))
      [(11, False, a), (12, False, b), (13, False, c)]
    middleCases = (\low, _ => void (LTImpliesNotGTE low (lteReflectsLTE 11 11 Refl))) :: (\_, _ => Refl) ::
      (\_, high => void (LTImpliesNotGTE high (lteReflectsLTE 13 13 Refl))) :: []
