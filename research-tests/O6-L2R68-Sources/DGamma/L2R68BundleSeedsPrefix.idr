module DGamma.L2R68BundleSeedsPrefix

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R23ChainWord
import DGamma.L2R68AttachmentSeedScan
import DGamma.L2R68BundleRetainsSeed
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The first nonempty prefix of a bundle with empty prior history reads
||| an actual key-bearing root; every longer prefix retains this reading.
export
0 bundleSeedsPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} ->
  {a, b, c, d, e : SystemState name key value world error} -> {core : Transitions a b} ->
  (edge : Transition c d) -> (rest : Transitions d e) ->
  (0 grammar : OrderedForcedRootBundle ne actor core [] (MoreTransitions edge rest)) ->
  (seen : Bool) -> (width : Nat) ->
  foldl attachmentSeedStep seen (take (S width) (chainWord (MoreTransitions edge rest))) = True
bundleSeedsPrefix (Fired ne ke action tag ran) rest (ForcedBundleInsert root comp _ _ exact (KeyReleased release) tail) seen width =
  trans (cong (\bit => foldl attachmentSeedStep bit (take width (chainWord rest)))
    (trans (cong (attachmentSeedStep seen) exact) (observe (dependencies (componentProvisions comp)) Refl (rootDeclares release))))
    (bundleRetainsSeed tail width)
  where
    0 observe : (keys : List key) -> (0 read : dependencies (componentProvisions comp) = keys) ->
      (0 nonempty : Elem (sharedProvision release) keys) ->
      attachmentSeedStep seen (the (Action name key value world error) (OInsert root Root comp)) = True
    observe [] _ nonempty = absurd nonempty
    observe (_ :: _) read _ = rewrite read in Refl
bundleSeedsPrefix _ _ (ForcedBundleInsert _ _ _ _ _ (EarlierForcedRoot none) _) _ _ = absurd none
bundleSeedsPrefix _ _ (ForcedBundleRetire _ _ _ _ none _ _ _ _) _ _ = absurd none
bundleSeedsPrefix _ _ (ForcedBundleRemove _ _ _ _ none _ _ _ _) _ _ = absurd none
