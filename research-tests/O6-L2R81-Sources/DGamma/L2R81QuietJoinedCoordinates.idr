module DGamma.L2R81QuietJoinedCoordinates

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R74QuietExtension
import DGamma.L2R74AnchorAtJoinedRoot
import DGamma.L2R74TargetAtJoinedRoot
import DGamma.L2R74TargetRows

%default total
%unbound_implicits off

||| Compare observations at two physically catalogued births over a shared
||| quiet prefix. Each catalog can have a different arbitrary later tail.
export
0 quietJoinedCoordinates : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {first, pivot, oldEnd, newEnd : SystemState name key value world error} ->
  {past : Transitions first pivot} -> {old : Transitions first oldEnd} -> {new : Transitions first newEnd} ->
  (lq : QuietExtension ne ke past old) -> (rq : QuietExtension ne ke past new) ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value past) ->
  (left : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value old) ->
  (right : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value new) ->
  (root : name) -> (comp : Component key value world error) -> (deltaL, deltaR : Nat) ->
  (laterL, laterR : List (RootCatalogEntry name key world error value)) ->
  (0 splitL : scanRootCatalog 0 left = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + deltaL) root comp :: laterL) ->
  (0 splitR : scanRootCatalog 0 right = scanRootCatalog 0 base ++ MkRootCatalogEntry (transitionCount past + deltaR) root comp :: laterR) ->
  (anchorOf ne ke left (transitionCount past + deltaL) = anchorOf ne ke right (transitionCount past + deltaR),
   targetPosition ne ke left (transitionCount past + deltaL) = targetPosition ne ke right (transitionCount past + deltaR))
quietJoinedCoordinates {ne} {ke} {past} lq rq base left right root comp deltaL deltaR laterL laterR splitL splitR =
  (sameAnchor, trans (targetAtJoinedRoot lq base left (MkRootCatalogEntry (transitionCount past + deltaL) root comp) laterL splitL)
    (trans (cong (\seen => targetRows (anchorOf ne ke base) seen (scanRootCatalog 0 base)) sameAnchor)
      (sym (targetAtJoinedRoot rq base right (MkRootCatalogEntry (transitionCount past + deltaR) root comp) laterR splitR))))
  where
    0 sameAnchor : anchorOf ne ke left (transitionCount past + deltaL) = anchorOf ne ke right (transitionCount past + deltaR)
    sameAnchor = trans (anchorAtJoinedRoot lq base left root comp deltaL laterL splitL)
      (sym (anchorAtJoinedRoot rq base right root comp deltaR laterR splitR))
