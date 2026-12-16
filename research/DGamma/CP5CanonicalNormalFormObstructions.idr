module DGamma.CP5CanonicalNormalFormObstructions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedObstruction
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalForcedInterleaving
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On the produced native normal form, an attempted earlier insertion at
||| a checked cut can be rejected only by the actual scope/release witnesses
||| of `FreshInsertDelay`. Its skipped gap cannot be erased by packing this
||| insertion immediately after that same native prefix. Freshness follows
||| from the produced occurrence permutation; it is not an extra premise.
export
0 stableNormalFormInsertionBypass : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (normal : StableNativeCommonCandidate ne ke protocol initial slots keys) ->
  {cut, beforeBirth, afterBirth : SystemState name key value world error} ->
  (prefixTape : Transitions initial cut) -> (span : Transitions cut beforeBirth) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) beforeBirth = Just (tag, afterBirth)) ->
  (tail : Transitions afterBirth (certifiedFinal (checkedCommonExecution (checkedSelection (stableNativeCandidate normal))))) ->
  appendTransitions prefixTape (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail)) =
    certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate normal))) ->
  checkedApplyAction @{ne} @{ke} (OInsert actor parent component) cut = Nothing ->
  (FreshInsertDelay ne parent span,
   {end : SystemState name key value world error} -> {packed : Transitions initial end} ->
   (remaining : List (Action name key value world error)) ->
   Not (CanonicalWord ne ke (allNativeActions prefixTape ++ OInsert actor parent component :: remaining) packed))
stableNormalFormInsertionBypass {name} {key} {world} {error} {value} ne ke protocol initial normal prefixTape span actor parent component tag fires tail
    split rejected =
  (reachedInsertionInterleaving ne ke protocol _ prefixTape span actor parent component tag fires tail split
    (selectedCapital (stableNativeCandidate normal)) (selectedStableFresh normal) rejected,
   blockedInsertionRejectsPacking (allNativeActions prefixTape) prefixWord actor parent component rejected)
  where
    0 prefixWord : CanonicalWord ne ke (allNativeActions prefixTape) prefixTape
    prefixWord = canonicalWordFromAligned (fst (alignedAppendSplit prefixTape
      (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail))
      (replace {p = AlignedTransitions name key world error value ne ke} (sym split)
        (replayAligned (selectedCapital (stableNativeCandidate normal))))))

||| At an actual earlier cut, a future insertion either already has a native
||| edge there or is obstructed by a first scope birth or physical key release.
public export
data CheckedInsertionPlacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (parent : Parent name) ->
  (component : Component key value world error) -> {source, cut : SystemState name key value world error} ->
  Transitions source cut -> Type where
  AllowedAtEarlierCut : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {parent : Parent name} ->
    {component : Component key value world error} -> {source, cut : SystemState name key value world error} -> {span : Transitions source cut} ->
    (tag : RuleTag) -> (afterState : SystemState name key value world error) ->
    (0 checked : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) source = Just (tag, afterState)) ->
    CheckedInsertionPlacement ne ke actor parent component span
  ObstructedAtEarlierCut : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {actor : name} -> {parent : Parent name} ->
    {component : Component key value world error} -> {source, cut : SystemState name key value world error} -> {span : Transitions source cut} ->
    (0 refused : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) source = Nothing) ->
    FreshInsertDelay ne parent span -> CheckedInsertionPlacement ne ke actor parent component span

||| Inspect rather than assume the early guard. A false result comes with
||| the exact intervening scope/release in the selected normal form itself.
export
0 inspectNormalFormInsertion : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial : SystemState name key value world error) -> {slots : List (GuardSlot name key world error value)} -> {keys : List (List Nat)} ->
  (normal : StableNativeCommonCandidate ne ke protocol initial slots keys) ->
  {cut, beforeBirth, afterBirth : SystemState name key value world error} ->
  (prefixTape : Transitions initial cut) -> (span : Transitions cut beforeBirth) ->
  (actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  (fires : checkedApplyAction @{ne} @{ke} (OInsert actor parent component) beforeBirth = Just (tag, afterBirth)) ->
  (tail : Transitions afterBirth (certifiedFinal (checkedCommonExecution (checkedSelection (stableNativeCandidate normal))))) ->
  appendTransitions prefixTape (appendTransitions span (MoreTransitions (Fired ne ke (OInsert actor parent component) tag fires) tail)) =
    certifiedTrace (checkedCommonExecution (checkedSelection (stableNativeCandidate normal))) ->
  CheckedInsertionPlacement ne ke actor parent component span
inspectNormalFormInsertion {name} {key} {world} {error} {value} ne ke protocol initial normal {cut} prefixTape span actor parent component tag fires tail split =
  inspect (checkedApplyAction @{ne} @{ke} (OInsert actor parent component) cut) Refl
  where
    0 inspect : (seen : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{ne} @{ke} (OInsert actor parent component) cut = seen -> CheckedInsertionPlacement ne ke actor parent component span
    inspect (Just (earlyTag, reached)) works = AllowedAtEarlierCut earlyTag reached works
    inspect Nothing refuses = ObstructedAtEarlierCut refuses
      (fst (stableNormalFormInsertionBypass ne ke protocol initial normal prefixTape span actor parent component tag fires tail split refuses))
