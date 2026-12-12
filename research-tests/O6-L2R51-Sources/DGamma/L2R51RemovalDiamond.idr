module DGamma.L2R51RemovalDiamond

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionCommuteCore
import DGamma.CP4DeletionRelationalBoundary
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Use the complete ordered binding list and ambient state, not equality
||| of erased registry uniqueness certificates or of native edge proofs.
export
0 endpointFromOrderedBindings : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (left, right : SystemState name key value world error) ->
  (0 sameWorld : worldState left = worldState right) ->
  (0 sameRows : bindings (registry left) = bindings (registry right)) ->
  (0 valid : registryWellFormed @{ne} @{ke} right = True) ->
  RelationalReplayEndpoint name key world error value ne ke left right
endpointFromOrderedBindings {name} {key} {world} {error} {value} ne ke
    left right sameWorld sameRows valid = MkRelationalReplayEndpoint
  (effectsEquivalent agreement) (controlsEquivalent agreement) valid
  where
    0 agreement : SystemEquivalent name key world error value ne ke left right
    agreement = runtimeSnapshotGivesSystemEquivalent ne ke left right
      (cong2 (MkRuntimeSnapshot {name} {key} {world} {error} {value}) sameWorld sameRows)
