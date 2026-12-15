module DGamma.R253FiveLegacyVerdict

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R224LegacySyntax
import DGamma.R248CheckLegacyBlocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Expose the five independent actual syntax guards in exactly the
||| checker order (tail first). No semantic LegacyActorOnly proof is
||| equated with syntactic acceptance by the old checker.
public export
0 r253FiveLegacyVerdict :
  {key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq Nat} -> {keyEq : DecEq key} ->
  {initial, final : SystemState Nat key value world error} -> {tape : Transitions initial final} ->
  (blocks : ActorBlockDecomposition Nat key world error value nameEq keyEq [0,3,2,1,4] tape) ->
  isJust (r248CheckLegacyBlocks blocks) =
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 4 (There (There (There (There Here)))))) && legacyBodySyntax (blockActorOnly (decomposedBlock blocks 1 (There (There (There Here))))) && legacyBodySyntax (blockActorOnly (decomposedBlock blocks 2 (There (There Here)))) && legacyBodySyntax (blockActorOnly (decomposedBlock blocks 3 (There Here))) && legacyBodySyntax (blockActorOnly (decomposedBlock blocks 0 Here)))
r253FiveLegacyVerdict blocks =
  classify
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 0 Here))) Refl
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 3 (There Here)))) Refl
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 2 (There (There Here))))) Refl
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 1 (There (There (There Here)))))) Refl
    (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 4 (There (There (There (There Here))))))) Refl
  where
    0 classify :
      (parent : Bool) -> (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 0 Here))) = parent ->
      (child : Bool) -> (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 3 (There Here)))) = child ->
      (two : Bool) -> (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 2 (There (There Here))))) = two ->
      (one : Bool) -> (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 1 (There (There (There Here)))))) = one ->
      (four : Bool) -> (legacyBodySyntax (blockActorOnly (decomposedBlock blocks 4 (There (There (There (There Here))))))) = four ->
      isJust (r248CheckLegacyBlocks blocks) = (four && one && two && child && parent)
    classify _ parentSeen _ childSeen _ twoSeen _ oneSeen False fourSeen = rewrite fourSeen in Refl
    classify _ parentSeen _ childSeen _ twoSeen False oneSeen True fourSeen = rewrite fourSeen in rewrite oneSeen in Refl
    classify _ parentSeen _ childSeen False twoSeen True oneSeen True fourSeen = rewrite fourSeen in rewrite oneSeen in rewrite twoSeen in Refl
    classify _ parentSeen False childSeen True twoSeen True oneSeen True fourSeen = rewrite fourSeen in rewrite oneSeen in rewrite twoSeen in rewrite childSeen in Refl
    classify False parentSeen True childSeen True twoSeen True oneSeen True fourSeen = rewrite fourSeen in rewrite oneSeen in rewrite twoSeen in rewrite childSeen in rewrite parentSeen in Refl
    classify True parentSeen True childSeen True twoSeen True oneSeen True fourSeen =
      rewrite fourSeen in rewrite oneSeen in rewrite twoSeen in rewrite childSeen in rewrite parentSeen in Refl
