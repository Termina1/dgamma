module DGamma.L2R31TerminalCatalog

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R7Classifier
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireScans
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A checked root-only tail starts exactly at the physical stem cut.
||| Earlier roots are allowed; their authentic order is kept in the scan.
export
0 rootRouteCatalogSplit : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (reader : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} -> {pre : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots boundary final) ->
  scanRootCatalog 0 (appendAvailability base (nativeTrailOfChain (rootRouteTrace route))) =
    scanRootCatalog 0 base ++ rootSpecCatalog (transitionCount pre) roots
rootRouteCatalogSplit ne ke reader {pre} base {roots} route =
  trans (fst (retireNativeScanAppend ne ke reader 0 0 base (nativeTrailOfChain (rootRouteTrace route))))
    (cong (scanRootCatalog 0 base ++) (trans
      (fst (rootRouteScans ne ke reader (transitionCount pre + 0) 0 route))
      (cong (\off => rootSpecCatalog off roots) (plusZeroRightNeutral (transitionCount pre)))))

||| Every root assigned by the consecutive route catalog is at/after start.
export
0 rootSpecAtOrAfter : {name, key, world, error : Type} -> {value : key -> Type} ->
  (start : Nat) -> (roots : List (name, Component key value world error)) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (rootSpecCatalog start roots)) -> LTE start (catalogOrdinal entry)
rootSpecAtOrAfter start [] entry member = absurd member
rootSpecAtOrAfter start ((root, comp) :: tail) _ Here = reflexive
rootSpecAtOrAfter start ((root, comp) :: tail) entry (There later) =
  lteSuccLeft (rootSpecAtOrAfter (S start) tail entry later)

||| The complete scanned fiber at the release cut equals the actual
||| consecutive tail, in order. Earlier prefix births may be forced, but
||| none can see this future cut. No exclusion oracle enters the premise.
export
0 exactTerminalAnchorFiber : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} -> {pre : Transitions initial boundary} ->
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value pre) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (slot : Nat) -> (0 count : transitionCount pre = S slot) ->
  (0 hit : Elem slot (scanReleaseOrdinals ne ke comp 0 (transitionCount pre) base)) ->
  placedRootsAt ne ke (appendAvailability base (nativeTrailOfChain (rootRouteTrace route))) (transitionCount pre) =
    rootSpecCatalog (transitionCount pre) ((seed, comp) :: roots)
exactTerminalAnchorFiber {name} {key} {world} {error} {value} ne ke seed comp {pre} base {roots} route slot count hit =
  trans (cong (filter atAnchor) (rootRouteCatalogSplit ne ke comp base route))
    (filterOrderedSplit atAnchor (scanRootCatalog 0 base) (rootSpecCatalog (transitionCount pre) ((seed, comp) :: roots)) before afterCut)
  where
    0 whole : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre (rootRouteTrace route))
    whole = appendAvailability base (nativeTrailOfChain (rootRouteTrace route))
    0 atAnchor : RootCatalogEntry name key world error value -> Bool
    atAnchor entry = anchorOf ne ke whole (catalogOrdinal entry) == Just (transitionCount pre)
    0 before : (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 base)) -> atAnchor entry = False
    before entry member = earlierOrdinalRejectsAnchor ne ke whole (catalogOrdinal entry) (transitionCount pre)
      (catalogBirthBeforeEnd base entry member)
    0 self : (n : Nat) -> (n == n) = True
    self Z = Refl
    self (S n) = self n
    0 afterCut : (entry : RootCatalogEntry name key world error value) ->
      (0 member : Elem entry (rootSpecCatalog (transitionCount pre) ((seed, comp) :: roots))) -> atAnchor entry = True
    afterCut entry member =
      rewrite trans (inheritedLastCutForRootRoute ne ke seed comp base route slot (catalogOrdinal entry) count
        (lteToLeTrue (rootSpecAtOrAfter (transitionCount pre) ((seed, comp) :: roots) entry member)) hit)
        (cong Just (sym count)) in self (transitionCount pre)
