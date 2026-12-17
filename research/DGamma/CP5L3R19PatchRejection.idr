module DGamma.CP5L3R19PatchRejection

import DGamma.CP5L3R18ClaimCollision

%default total
%unbound_implicits off

public export
data L3R19PatchRejection
  = L3R19ConflictingClaims L3R18ClaimCollision
  | L3R19ProtectedSource Nat
  | L3R19ProtectedOldImage Nat
  | L3R19ProtectedTarget Nat
  | L3R19UncoveredOldImage Nat
  | L3R19EscapingTarget Nat
