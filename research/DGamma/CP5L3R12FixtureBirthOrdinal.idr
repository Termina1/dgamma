module DGamma.CP5L3R12FixtureBirthOrdinal

%default total
%unbound_implicits off

||| Candidate unique physical insertion coordinate for each fixture name.
||| The site-law proof, not this table, establishes its native exhaustiveness.
public export
l3r12FixtureBirthOrdinal : Nat -> Maybe Nat
l3r12FixtureBirthOrdinal 0 = Just 0
l3r12FixtureBirthOrdinal 1 = Just 2
l3r12FixtureBirthOrdinal 2 = Just 4
l3r12FixtureBirthOrdinal 3 = Just 8
l3r12FixtureBirthOrdinal (S (S (S (S other)))) = Nothing
