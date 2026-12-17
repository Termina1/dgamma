module DGamma.R247SharedReleaseBlocksInsertion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorOpen
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently of the source grammar, the observed shared permitted
||| declarations disable the provision-disjointness test while the distinct
||| child's row is present. This does not claim it was the last blocker.
public export
0 r247SharedReleaseBlocksInsertion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root : name) ->
  {owner : name} -> {first, end : SystemState name key value world error} ->
  {core : Transitions first end} -> (component : Component key value world error) ->
  (release : AttachedRelease name key world error value nameEq owner core component) ->
  Not (root = releasedChild release) ->
  registryWellFormed @{nameEq} @{keyEq} {name} {key} {value} {world} {error} (actionBeforeState (releaseOccurrence release)) = True ->
  provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
    (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release)))) = False
r247SharedReleaseBlocksInsertion {name} {key} {world} {error} {value} nameEq keyEq root component release distinct good =
  observe (provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
    (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release))))) Refl
  where
    0 sourcePairwise : pairwiseProvisionInvariant @{keyEq} {name} {key} {value} {world} {error} (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release)))) = True
    sourcePairwise = registryWellFormedPairwiseOpenAnchor nameEq keyEq (actionBeforeState (releaseOccurrence release)) good

    0 observe : (observed : Bool) -> provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
      (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release)))) = observed ->
      provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
      (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release)))) = False
    observe False exact = exact
    observe True exact = void (distinct (pairwiseSharedProvisionSameName keyEq
      (Bind root (freshFiber component Root) :: registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release))))
      (rewrite exact in sourcePairwise) root (releasedChild release) (freshFiber component Root) (releasedFiber release)
      Here (There (lookupEntryElemOpenAnchor nameEq (releasedChild release)
        (registryFibers {name} {key} {value} {world} {error} (registry (actionBeforeState (releaseOccurrence release)))) (releasedFiber release)
        (lookupFiberEntries nameEq (releasedChild release) (releasedFiber release)
          (registry (actionBeforeState (releaseOccurrence release))) (releaseFound release))))
      (sharedProvision release) (rootDeclares release) (childDeclares release)))
