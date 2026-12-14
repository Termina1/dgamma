module DGamma.R248LiteralGenerationMap

import DGamma.CP3

%default total
%unbound_implicits off

||| Candidate for literal external inputs: leave names and all root birth
||| coordinates fixed, and exchange just the child birth ordinals 3/11.
||| Its actual bilateral root and generated-tree laws are checked separately.
public export
0 r248LiteralGenerationMap : RegistrationGenerationBijection Nat
r248LiteralGenerationMap = MkRegistrationGenerationBijection move move inverse inverse
  where
    position : Nat -> Nat
    position 3 = 11
    position 11 = 3
    position other = other

    move : RegistrationGeneration Nat -> RegistrationGeneration Nat
    move (MkRegistrationGeneration n ordinal) = MkRegistrationGeneration n (position ordinal)

    0 fixedTwice : (ordinal : Nat) -> position (position ordinal) = ordinal
    fixedTwice 0 = Refl
    fixedTwice 1 = Refl
    fixedTwice 2 = Refl
    fixedTwice 3 = Refl
    fixedTwice 4 = Refl
    fixedTwice 5 = Refl
    fixedTwice 6 = Refl
    fixedTwice 7 = Refl
    fixedTwice 8 = Refl
    fixedTwice 9 = Refl
    fixedTwice 10 = Refl
    fixedTwice 11 = Refl
    fixedTwice (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))) = Refl

    0 inverse : (stamp : RegistrationGeneration Nat) -> move (move stamp) = stamp
    inverse (MkRegistrationGeneration n ordinal) = cong (MkRegistrationGeneration n) (fixedTwice ordinal)
