module DGamma.CP5L3R21FixedMaps

import DGamma.CP3
import DGamma.CP5L3R7SiblingRenamings

%default total
%unbound_implicits off

||| CP3's stipulated fixed raw and historical maps, separate from the
||| ancestry matcher. They swap raw 1/2 and physical birth ordinals 3/5.
||| Both inverses hold on the entire domain, not only observed rows.
public export
l3r21FixedMaps : (NameBijection Nat, RegistrationGenerationBijection Nat)
l3r21FixedMaps = (fst l3r7SiblingRenamings,
  MkRegistrationGenerationBijection forward backward leftInverse rightInverse)
  where
    birth : Nat -> Nat
    birth 0 = 0
    birth 1 = 1
    birth 2 = 2
    birth 3 = 5
    birth 4 = 4
    birth 5 = 3
    birth (S (S (S (S (S (S rest)))))) = S (S (S (S (S (S rest)))))

    0 birthInvolution : (site : Nat) -> birth (birth site) = site
    birthInvolution 0 = Refl
    birthInvolution 1 = Refl
    birthInvolution 2 = Refl
    birthInvolution 3 = Refl
    birthInvolution 4 = Refl
    birthInvolution 5 = Refl
    birthInvolution (S (S (S (S (S (S rest)))))) = Refl

    forward : RegistrationGeneration Nat -> RegistrationGeneration Nat
    forward (MkRegistrationGeneration actor site) =
      MkRegistrationGeneration (renameForward (fst l3r7SiblingRenamings) actor) (birth site)

    backward : RegistrationGeneration Nat -> RegistrationGeneration Nat
    backward (MkRegistrationGeneration actor site) =
      MkRegistrationGeneration (renameBackward (fst l3r7SiblingRenamings) actor) (birth site)

    0 leftInverse : (stamp : RegistrationGeneration Nat) -> backward (forward stamp) = stamp
    leftInverse (MkRegistrationGeneration actor site) =
      rewrite renameLeftInverse (fst l3r7SiblingRenamings) actor in rewrite birthInvolution site in Refl

    0 rightInverse : (stamp : RegistrationGeneration Nat) -> forward (backward stamp) = stamp
    rightInverse (MkRegistrationGeneration actor site) =
      rewrite renameRightInverse (fst l3r7SiblingRenamings) actor in rewrite birthInvolution site in Refl
