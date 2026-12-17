module DGamma.CP5L3R7SiblingRenamings

import DGamma.CP3

%default total
%unbound_implicits off

||| Candidate fixed map, with actual inverses on the ENTIRE infinite domain.
||| The crossed retirements refer to current sibling births (1,2) and (2,4).
||| Root (0,0) and grandchild (3,8) remain fixed. Acceptance is a separate
||| chronological/scanner and current-lookup obligation.
public export
l3r7SiblingRenamings : (NameBijection Nat, RegistrationGenerationBijection Nat)
l3r7SiblingRenamings =
  (MkNameBijection swapSibling swapSibling rawInvolution rawInvolution,
   MkRegistrationGenerationBijection swapStamp swapStamp stampInvolution stampInvolution)
  where
    swapSibling : Nat -> Nat
    swapSibling 0 = 0
    swapSibling 1 = 2
    swapSibling 2 = 1
    swapSibling (S (S (S rest))) = S (S (S rest))

    0 rawInvolution : (n : Nat) -> swapSibling (swapSibling n) = n
    rawInvolution 0 = Refl
    rawInvolution 1 = Refl
    rawInvolution 2 = Refl
    rawInvolution (S (S (S rest))) = Refl

    swapBirth : Nat -> Nat
    swapBirth 0 = 0
    swapBirth 1 = 1
    swapBirth 2 = 4
    swapBirth 3 = 3
    swapBirth 4 = 2
    swapBirth (S (S (S (S (S rest))))) = S (S (S (S (S rest))))

    0 birthInvolution : (n : Nat) -> swapBirth (swapBirth n) = n
    birthInvolution 0 = Refl
    birthInvolution 1 = Refl
    birthInvolution 2 = Refl
    birthInvolution 3 = Refl
    birthInvolution 4 = Refl
    birthInvolution (S (S (S (S (S rest))))) = Refl

    swapStamp : RegistrationGeneration Nat -> RegistrationGeneration Nat
    swapStamp (MkRegistrationGeneration child born) = MkRegistrationGeneration (swapSibling child) (swapBirth born)

    0 stampInvolution : (stamp : RegistrationGeneration Nat) -> swapStamp (swapStamp stamp) = stamp
    stampInvolution (MkRegistrationGeneration child born) =
      rewrite rawInvolution child in rewrite birthInvolution born in Refl
