module DGamma.CP5L3R19CheckPatchEdge

import DGamma.CP3
import DGamma.CP5L3R19ClaimLookup
import DGamma.CP5L3R19EdgeClosure
import DGamma.CP5L3R19FindClaim
import DGamma.CP5L3R19PatchRejection
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Check both finite coverage obligations, after rejecting protected
||| coordinates. The two searches return exact member positions.
public export
l3r19CheckPatchEdge : DecEq Nat -> (old : NameBijection Nat) -> (protectLeft, protectRight : Nat -> Bool) ->
  (batch : List (Nat, Nat)) -> (edge : (Nat, Nat)) ->
  Either L3R19PatchRejection (L3R19EdgeClosure old protectLeft protectRight batch edge)
l3r19CheckPatchEdge natEq old protectLeft protectRight batch edge =
  case decEq @{the (DecEq Bool) %search} (protectLeft (fst edge)) False of
    No _ => Left (L3R19ProtectedSource (fst edge))
    Yes allowedSource => case decEq @{the (DecEq Bool) %search} (protectRight (renameForward old (fst edge))) False of
      No _ => Left (L3R19ProtectedOldImage (renameForward old (fst edge)))
      Yes allowedOld => case decEq @{the (DecEq Bool) %search} (protectRight (snd edge)) False of
        No _ => Left (L3R19ProtectedTarget (snd edge))
        Yes allowedTarget => case l3r19FindClaim natEq snd batch (renameForward old (fst edge)) of
          L3R19ClaimMiss _ => Left (L3R19UncoveredOldImage (renameForward old (fst edge)))
          L3R19ClaimHit oldCover atOld exactOld => case l3r19FindClaim natEq (\pair => renameForward old (fst pair)) batch (snd edge) of
            L3R19ClaimMiss _ => Left (L3R19EscapingTarget (snd edge))
            L3R19ClaimHit newCover atNew exactNew => Right (MkL3R19EdgeClosure allowedSource allowedOld allowedTarget
              (oldCover ** (atOld, exactOld)) (newCover ** (atNew, exactNew)))
