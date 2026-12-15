module DGamma.CP5L3R12FixtureInsertionSiteLaw

import DGamma.Calculus
import DGamma.CP5L3R12FixtureBirthOrdinal

%default total
%unbound_implicits off

||| Includes root and generated births; all other actions are irrelevant
||| to raw-name insertion uniqueness.
public export
L3R12FixtureInsertionSiteLaw : Nat -> Action Nat Void (const Unit) Unit Void -> Type
L3R12FixtureInsertionSiteLaw ordinal (OInsert actor parent component) = l3r12FixtureBirthOrdinal actor = Just ordinal
L3R12FixtureInsertionSiteLaw _ _ = Unit
