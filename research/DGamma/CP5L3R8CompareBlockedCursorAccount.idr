module DGamma.CP5L3R8CompareBlockedCursorAccount

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R4BlockedOriginalCell
import DGamma.CP5L3R8BlockedCursorAccount
import DGamma.CP5L3R8CatalogShape
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8CompareActualCatalogOutputs
import DGamma.CP5L3R8PlacedCursorDifferent
import DGamma.CP5L3R8YieldCursorAt
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.Metatheory
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the native account to compare actual yielded components, not slots
||| or ranks alone. The unresolved branch has different real pending
||| cursors (on both sides of the Inserts), equal rank, and equal finite
||| output observations; it still has no full catalog-image equality.
export
0 l3r8CompareBlockedCursorAccount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq left right} ->
  {leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left} ->
  {rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right} ->
  {actor : name} ->
  {0 matched : GeneratedOrchestrationMatched name key world error value nameEq left right (generatedGenerationBijection inputs)} ->
  {cell : BlockedSharedOriginalCell name key world error value nameEq keyEq inputs leftCapital rightCapital actor} ->
  (observed : L3R8BlockedCursorAccount name key world error value protocol nameEq keyEq inputs leftCapital rightCapital matched cell) ->
  Either
    (Dec (deletedComponent (blockedLeftClosing cell) = deletedComponent (blockedRightClosing cell)))
    ( Not (yieldTag (locatedYield (leftPlacement observed)) = yieldTag (locatedYield (rightPlacement observed))),
      childRegistrationRank (locatedYield (leftPlacement observed)) = childRegistrationRank (locatedYield (rightPlacement observed)),
      l3r8CatalogShape (deletedComponent (blockedLeftClosing cell)) = l3r8CatalogShape (deletedComponent (blockedRightClosing cell)),
      Not (l3r8YieldCursorAt nameEq (deletedParent (blockedLeftClosing cell)) (registrationBefore (deletedOccurrence (blockedLeftClosing cell))) =
           l3r8YieldCursorAt nameEq (deletedParent (blockedRightClosing cell)) (registrationBefore (deletedOccurrence (blockedRightClosing cell)))),
      Not (l3r8YieldCursorAt nameEq (deletedParent (blockedLeftClosing cell)) (registrationAfter (deletedOccurrence (blockedLeftClosing cell))) =
           l3r8YieldCursorAt nameEq (deletedParent (blockedRightClosing cell)) (registrationAfter (deletedOccurrence (blockedRightClosing cell)))))
l3r8CompareBlockedCursorAccount {nameEq} {keyEq} {protocol} observed =
  case l3r8CompareActualCatalogOutputs keyEq protocol nameEq (locatedYield (leftPlacement observed)) (locatedYield (rightPlacement observed)) of
    Left (Yes same) => Left (Yes (justInjective (trans (sym (catalogYieldsComponent (locatedYield (leftPlacement observed))))
      (trans same (catalogYieldsComponent (locatedYield (rightPlacement observed)))))))
    Left (No distinct) => Left (No (\same => distinct (trans (catalogYieldsComponent (locatedYield (leftPlacement observed)))
      (trans (cong Just same) (sym (catalogYieldsComponent (locatedYield (rightPlacement observed))))))))
    Right (tags, rank, shape) => case l3r8PlacedCursorDifferent (leftPlacement observed) (rightPlacement observed) tags of
      (pre, post) => Right (tags, rank, shape, pre, post)
