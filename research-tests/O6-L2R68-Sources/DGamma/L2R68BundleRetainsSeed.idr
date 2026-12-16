module DGamma.L2R68BundleRetainsSeed

import Data.List
import Decidable.Equality
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R23ChainWord
import DGamma.L2R68AttachmentSeedScan
import DGamma.Metatheory

%default total
%unbound_implicits off

||| All edges of a production bundle preserve a seed already seen,
||| including its authenticated same-bundle root controls.
export
0 bundleRetainsSeed : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {actor : name} -> {prior : List name} ->
  {a, b, c, d : SystemState name key value world error} ->
  {core : Transitions a b} -> {bundle : Transitions c d} ->
  (0 grammar : OrderedForcedRootBundle ne actor core prior bundle) -> (width : Nat) ->
  foldl attachmentSeedStep True (take width (chainWord bundle)) = True
bundleRetainsSeed grammar Z = Refl
bundleRetainsSeed ForcedBundleEnd (S k) = Refl
bundleRetainsSeed (ForcedBundleInsert root comp (Fired ne ke action tag ran) rest label _ tail) (S k) =
  trans (cong (\bit => foldl attachmentSeedStep bit (take k (chainWord rest)))
    (trans (cong (attachmentSeedStep True) label) (observe (dependencies (componentProvisions comp)) Refl)))
    (bundleRetainsSeed tail k)
  where
    0 observe : (keys : List key) -> (0 read : dependencies (componentProvisions comp) = keys) ->
      attachmentSeedStep True (the (Action name key value world error) (OInsert root Root comp)) = True
    observe [] read = rewrite read in Refl
    observe (_ :: _) read = rewrite read in Refl
bundleRetainsSeed (ForcedBundleRetire root _ (Fired ne ke action tag ran) rest _ _ _ label tail) (S k) =
  trans (cong (\bit => foldl attachmentSeedStep bit (take k (chainWord rest))) (cong (attachmentSeedStep True) label))
    (bundleRetainsSeed tail k)
bundleRetainsSeed (ForcedBundleRemove root _ (Fired ne ke action tag ran) rest _ _ _ label tail) (S k) =
  trans (cong (\bit => foldl attachmentSeedStep bit (take k (chainWord rest))) (cong (attachmentSeedStep True) label))
    (bundleRetainsSeed tail k)
