module DGamma.L2R74TargetAtJoinedRoot

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R23GroupRanks
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R74QuietExtension
import DGamma.L2R74NativeJoinMember
import DGamma.L2R74TargetFactor
import DGamma.L2R74TargetRows
import DGamma.L2R74TargetRowsAgreement

%default total
%unbound_implicits off

||| Compute the full moved target using its actual earlier rows and their
||| prefix anchors. Keep the moved root's own whole-tape anchor explicit.
export
0 targetAtJoinedRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, pivot, final : SystemState name key value world error} ->
  {past : Transitions initial pivot} -> {whole : Transitions initial final} ->
  (region : QuietExtension ne ke past whole) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (chosen : RootCatalogEntry name key world error value) -> (later : List (RootCatalogEntry name key world error value)) ->
  (0 split : scanRootCatalog 0 trail = scanRootCatalog 0 base ++ chosen :: later) ->
  targetPosition ne ke trail (catalogOrdinal chosen) =
    targetRows (anchorOf ne ke base) (anchorOf ne ke trail (catalogOrdinal chosen)) (scanRootCatalog 0 base)
targetAtJoinedRoot {name} {key} {world} {error} {value} {ne} {ke} {past}
    (MkQuietExtension tail seen Refl quiet) base trail chosen later split =
  case nativeJoinMember trail prior later chosen split of
    (member ** earlier) => trans (targetFactor ne ke trail (catalogOrdinal chosen) prior
      (trans (filterEarlierRanks chosen (nativeSlotOrder 0 trail) member) earlier))
      (targetRowsAgreement (anchorOf ne ke trail) (anchorOf ne ke base)
        (anchorOf ne ke trail (catalogOrdinal chosen)) (anchorOf ne ke trail (catalogOrdinal chosen)) prior Refl rowAnchor)
  where
    0 prior : List (RootCatalogEntry name key world error value)
    prior = scanRootCatalog 0 base

    0 rowAnchor : (e : RootCatalogEntry name key world error value) -> (0 present : Elem e prior) ->
      anchorOf ne ke trail (catalogOrdinal e) = anchorOf ne ke base (catalogOrdinal e)
    rowAnchor e present = nativePrefixAnchor ne ke (catalogComponent e) base seen trail (catalogOrdinal e)
      (catalogBirthBeforeEnd base e present)
