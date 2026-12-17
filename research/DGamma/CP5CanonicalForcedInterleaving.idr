module DGamma.CP5CanonicalForcedInterleaving

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedObstruction
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a proposed early insertion at a genuinely reached prefix of the
||| tape. An insertion later in that same fresh tape is never blocked here
||| by its own name. If the early cut does not permit the insertion, the
||| actual gap therefore contains the scope birth or the physical key
||| release, with the original first-obstruction proof from the guard.
export
0 reachedInsertionInterleaving : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, cut, beforeBirth, afterBirth, end : SystemState name key value world error} ->
  (whole : Transitions initial end) -> (prefixTape : Transitions initial cut) -> (span : Transitions cut beforeBirth) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) beforeBirth = Just (tag, afterBirth)) ->
  (tail : Transitions afterBirth end) ->
  appendTransitions prefixTape (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail)) = whole ->
  ReplayInvariantBundle name key world error value protocol ne ke whole ->
  UniqueRawNameInsertions name key world error value ne ke whole ->
  checkedApplyAction @{ne} @{ke} (OInsert actor parent component) cut = Nothing -> FreshInsertDelay ne parent span
reachedInsertionInterleaving {name} {key} {world} {error} {value} ne ke protocol {cut} whole prefixTape span actor parent component tag fires tail
    split capital unique refuses =
  atCheckedCut (alignedAppendSplit prefixTape (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail))
    (replace {p = AlignedTransitions name key world error value ne ke} (sym split) (replayAligned capital)))
  where
    0 fresh : (resident : Maybe (Fiber name key value world error)) ->
      lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry cut) = resident ->
      lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry cut) = Nothing
    fresh Nothing read = read
    fresh (Just fiber) read = void (o19PresentExcludesLaterBirth ne ke protocol whole prefixTape
      (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail)) split capital unique actor fiber read
      parent component (MkLocatedActionOccurrence _ _ span (Fired ne ke (OInsert actor parent component) tag fires) tail Refl Refl))

    0 atCheckedCut : (AlignedTransitions name key world error value ne ke prefixTape,
      AlignedTransitions name key world error value ne ke
        (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail))) -> FreshInsertDelay ne parent span
    atCheckedCut (prefixAligned, suffixAligned) = freshInsertDelayWitness ne ke actor parent component span
      (fst (alignedAppendSplit span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail) suffixAligned))
      (alignedTraceWellFormedEnd ne ke prefixTape prefixAligned (replayInitialWellFormed capital))
      (fresh (lookupFiber @{ne} actor (registry cut)) Refl) refuses tag fires

||| If a packing policy proposes this insertion after the same action
||| prefix, no checked trace realises that proposal. Deterministic native
||| evaluation, not independence or an assumed adjacent swap, pins the cut.
export
0 blockedInsertionRejectsPacking : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, cut, end : SystemState name key value world error} ->
  {prefixTape : Transitions initial cut} -> {proposed : Transitions initial end} ->
  (prefixWord : List (Action name key value world error)) -> CanonicalWord ne ke prefixWord prefixTape ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  checkedApplyAction @{ne} @{ke} (OInsert actor parent component) cut = Nothing ->
  (remaining : List (Action name key value world error)) ->
  Not (CanonicalWord ne ke (prefixWord ++ OInsert actor parent component :: remaining) proposed)
blockedInsertionRejectsPacking {ne} {ke} {cut} prefixWord ran actor parent component refused remaining proposed =
  case splitCanonicalWord prefixWord (OInsert actor parent component :: remaining) proposed of
    (proposedCut ** past ** future ** (_, reached, crosses)) => contradiction reached crosses
  where
    0 contradiction : {early, final : SystemState name key value world error} -> {past : Transitions initial early} ->
      {later : Transitions early final} -> CanonicalWord ne ke prefixWord past ->
      CanonicalWord ne ke (OInsert actor parent component :: remaining) later -> Void
    contradiction {early} reached (WordStep {middle} _ tag fires _ _) = nothingIsNotJust
      (trans (sym refused) (replace {p = \at => checkedApplyAction @{ne} @{ke} (OInsert actor parent component) at = Just (tag, middle)}
        (canonicalWordSameEnd reached ran) fires))

||| Group 0 is the literal external prefix; each successive group is one
||| support episode and its assigned orchestration. Nondecreasing groups
||| forbid any return to an earlier block after leaving it.
public export
data ContiguousGuardBlocks : (group : Nat -> Nat) -> List Nat -> Type where
  EndGuardBlocks : {group : Nat -> Nat} -> ContiguousGuardBlocks group []
  LastGuardBlock : {group : Nat -> Nat} -> {x : Nat} -> ContiguousGuardBlocks group [x]
  NextGuardBlock : {group : Nat -> Nat} -> {x, y : Nat} -> {later : List Nat} ->
    LTE (group x) (group y) -> ContiguousGuardBlocks group (y :: later) -> ContiguousGuardBlocks group (x :: y :: later)

||| Retain the block-shaped corollary exactly where the preferred
||| chronology has that shape and the whole *licensed* native check passes.
||| The main occurrence normal form need not admit such a block structure.
export
0 nonInterleavedLicensedMinimum : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial : SystemState name key value world error} -> {0 empty : bindings (registry initial) = []} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} ->
  (roster, goal : List Nat) -> UniqueKeys roster -> PriorityOrder edge rank roster goal ->
  isJust (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits goal) = True ->
  (group : Nat -> Nat) -> ContiguousGuardBlocks group goal ->
  (best : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial empty edge label permits) (allOccurrenceOrders roster)) ->
  (selectedWord best = goal, ContiguousGuardBlocks group (selectedWord best))
nonInterleavedLicensedMinimum roster goal distinct greedy checked group blocks best =
  keep (checkedLicensedPriorityWins roster goal distinct greedy checked best)
  where
    0 keep : selectedWord best = goal -> (selectedWord best = goal, ContiguousGuardBlocks group (selectedWord best))
    keep same = (same, replace {p = ContiguousGuardBlocks group} (sym same) blocks)
