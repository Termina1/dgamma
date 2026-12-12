module DGamma.R236Clip16Safety

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R234OriginalDisposal
import DGamma.R235OriginalSelectionSafety
import DGamma.R236ReselectedSafety
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Sanction the very changed clip-16 nomination returned from the old one.
||| It carries the checker's Just equation, not an independent selection.
export
0 r236Clip16SafeSelection :
  (picked : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition **
   (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
      (licensedAlignment r213PairPlan) = Just picked,
    AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
      (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
      (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle))
r236Clip16SafeSelection = attach (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
  4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
  (licensedAlignment r213PairPlan) r214bPairBundle cut16Safety r235Clip16Picked
  where
    0 attach : {name, key, world, error : Type} -> {value : key -> Type} ->
      (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
      (left, right : name) -> (different : Not (left = right)) ->
      {a, z : SystemState name key value world error} -> (run : Transitions a z) ->
      (old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run) ->
      (aligned : AlignedTransitions name key world error value nameEq keyEq run) ->
      (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq run) ->
      (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq
        (MkAdjacentActorOrderSwap [] left right [] Refl Refl different) run old bundle) ->
      (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old **
        r234ReselectOriginalPair nameEq keyEq left right different run old aligned = Just picked) ->
      (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old **
        (r234ReselectOriginalPair nameEq keyEq left right different run old aligned = Just picked,
         AdjacentActorSwapSafety name key world error value protocol nameEq keyEq
          (MkAdjacentActorOrderSwap [] left right [] Refl Refl different) run (reselected picked) bundle))
    attach nameEq keyEq protocol left right different run old aligned bundle safe (picked ** origin) =
      (picked ** (origin, r236SafetyAtReselected {old} {premises = bundle} different safe picked))
