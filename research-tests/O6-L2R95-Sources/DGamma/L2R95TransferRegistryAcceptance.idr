module DGamma.L2R95TransferRegistryAcceptance

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91AcceptedChainsAtTarget
import DGamma.L2R91FixedParentsDecision
import DGamma.L2R91FixedPairwiseDecision
import DGamma.L2R91FixedViewsDecision

%default total
%unbound_implicits off

||| Recheck the four finite registry observations on the identical state.
||| The chain proof transfers positive path certificates, not Boolean equality.
export
0 transferRegistryAcceptance : {name, key, world, error : Type} -> {value : key -> Type} ->
  (oldName, newName : DecEq name) -> (oldKey, newKey : DecEq key) ->
  (target : SystemState name key value world error) ->
  (0 accepted : registryWellFormed @{oldName} @{oldKey} target = True) ->
  registryWellFormed @{newName} @{newKey} target = True
transferRegistryAcceptance {name} {key} {world} {error} {value} oldName newName oldKey newKey target accepted =
  case split (parents oldName) (chains oldName && provisions oldKey && views oldName oldKey) accepted of
    (parentsOK, remaining) =>
      case split (chains oldName) (provisions oldKey && views oldName oldKey) remaining of
        (chainsOK, remainingTwo) => case split (provisions oldKey) (views oldName oldKey) remainingTwo of
          (provisionsOK, viewsOK) => cong2 (\l, r => l && r)
            (trans (sym (fixedParentsDecision oldName newName rows cells)) parentsOK)
            (cong2 (\l, r => l && r) (acceptedChainsAtTarget oldName newName (S (length rows)) rows cells chainsOK)
              (cong2 (\l, r => l && r) (trans (sym (fixedPairwiseDecision oldKey newKey rows)) provisionsOK)
                (trans (sym (fixedViewsDecision oldName newName oldKey newKey rows cells)) viewsOK)))
  where
    0 cells : Registry name key value world error
    cells = registry target

    0 rows : List (Binding name (FiberAt name key value world error))
    rows = registryFibers cells

    0 parents : DecEq name -> Bool
    parents ne = parentsInvariant @{ne} rows cells

    0 chains : DecEq name -> Bool
    chains ne = chainsInvariant @{ne} (S (length rows)) rows cells

    0 provisions : DecEq key -> Bool
    provisions ke = pairwiseProvisionInvariant @{ke} rows

    0 views : DecEq name -> DecEq key -> Bool
    views ne ke = viewsInvariant @{ne} @{ke} rows cells

    0 split : (left, right : Bool) -> (0 both : (left && right) = True) -> (left = True, right = True)
    split True _ both = (Refl, both)
    split False _ both = void (absurd both)
