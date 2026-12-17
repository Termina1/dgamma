module DGamma.CP5ReachedSelectedDomain

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration

import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5R216OriginalRelease
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5RetirementHistorySpike
import DGamma.CP5ReachedSelectedSupport
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Native execution can lose a present name only at its actual O-Remove.
export
0 reachedPreservedOrRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, final : SystemState name key value world error} ->
  (trace : Transitions first final) -> AlignedTransitions name key world error value ne ke trace ->
  (actor : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry first) = Just cell ->
  Either (LocatedActionOccurrence (ORemove actor) trace)
    (peer : Fiber name key value world error ** lookupFiber @{ne} actor (registry final) = Just peer)
reachedPreservedOrRemove NoTransitions AlignedEnd actor cell present = Right (cell ** present)
reachedPreservedOrRemove {name} {key} {world} {error} {value} {ne} {ke} {first}
    _ (AlignedStep {middle} action tag checked rest next) actor cell present =
  case decEq @{ne} actor (actionOwner action) of
    No foreign => proceed cell (trans (systemLocalUpdateForeign ne actor (actionOwner action) foreign first middle
      (applyActionLocalUpdate ne ke action first middle tag raw)) present)
    Yes owner => local action Refl owner checked
  where
    0 raw : applyAction @{ne} @{ke} action first = Just (tag, middle)
    raw = checkedActionProjects ne ke action first middle tag checked

    0 result : Type
    result = Either (LocatedActionOccurrence (ORemove actor) (MoreTransitions (Fired ne ke action tag checked) rest))
      (peer : Fiber name key value world error ** lookupFiber @{ne} actor (registry final) = Just peer)

    0 proceed : (updated : Fiber name key value world error) -> lookupFiber @{ne} actor (registry middle) = Just updated -> result
    proceed updated afterCut = case reachedPreservedOrRemove rest next actor updated afterCut of
      Left remove => Left (currentBirthPrependLocation name key world error value (Fired ne ke action tag checked) rest (ORemove actor) remove)
      Right peer => Right peer

    0 lifecycle : (act : Action name key value world error) -> isLifecycleAction act = True -> actor = actionOwner act ->
      checkedApplyAction @{ne} @{ke} act first = Just (tag, middle) -> result
    lifecycle act kind same ran = case currentLifecycleTargetPresent name key world error value ne ke act kind
        first middle tag (checkedActionProjects ne ke act first middle tag ran) of
      (updated ** read) => proceed updated (replace {p = \n => lookupFiber @{ne} n (registry middle) = Just updated} (sym same) read)

    0 cannotReinsert : (start : SystemState name key value world error) -> (p : Parent name) ->
      (c : Component key value world error) ->
      lookupFiber @{ne} actor (registry start) = Just cell -> applyAction @{ne} @{ke} (OInsert actor p c) start = Just (tag, middle) -> Void
    cannotReinsert (MkSystemState w registry) p c isPresent ran =
      case foreignInsertPlanView ne ke actor p c w registry tag middle ran of
        MkForeignInsertPlanView absent _ => nothingIsNotJust (trans (sym absent) isPresent)

    0 retire : (start : SystemState name key value world error) -> applyAction @{ne} @{ke} (ORetire actor) start = Just (tag, middle) -> result
    retire (MkSystemState w table) ran = case retireSuccessView ne ke actor w table tag middle ran of
      MkRetireSuccessView old found => proceed (retireFiber old) (lookupReplacedFiber @{ne} actor old (retireFiber old) table found)

    0 local : (act : Action name key value world error) -> action = act -> actor = actionOwner act ->
      checkedApplyAction @{ne} @{ke} act first = Just (tag, middle) -> result
    local (OInsert _ p c) _ Refl ran = void (cannotReinsert first p c present (checkedActionProjects ne ke (OInsert actor p c) first middle tag ran))
    local (ORetire _) _ Refl ran = retire first (checkedActionProjects ne ke (ORetire actor) first middle tag ran)
    local (ORemove n) exact same _ = Left (MkLocatedActionOccurrence first middle NoTransitions (Fired ne ke action tag checked) rest
      (trans exact (cong ORemove (sym same))) Refl)
    local act@(LBegin _) _ same ran = lifecycle act Refl same ran
    local act@(LAdvance _) _ same ran = lifecycle act Refl same ran
    local act@(LDivert _) _ same ran = lifecycle act Refl same ran
    local act@(LLeave _) _ same ran = lifecycle act Refl same ran
    local act@(LUnload _) _ same ran = lifecycle act Refl same ran

||| A name absent from a cut and later observed present must have a literal
||| birth in the physical suffix. Other already present names need no birth.
export
0 reachedAbsentThenBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, final : SystemState name key value world error} ->
  (trace : Transitions first final) -> AlignedTransitions name key world error value ne ke trace ->
  (actor : name) -> lookupFiber {world} {error} {value} @{ne} actor (registry first) = Nothing ->
  (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry final) = Just cell ->
  LocatedActionOccurrence (OInsert actor (fiberParent cell) (fiberComponent cell)) trace
reachedAbsentThenBirth {name} {key} {world} {error} {value} {ne} {ke} {first} {final} trace aligned actor absent =
  \cell, found => go trace aligned (\_, hit => hit) missing actor cell found Refl
  where
    0 result : name -> (Parent name, Component key value world error) -> Type
    result n (p, c) = n = actor -> LocatedActionOccurrence (OInsert n p c) trace

    0 missing : (n : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} n (registry first) = Just cell ->
      result n (fiberParent cell, fiberComponent cell)
    missing n cell found same = void (nothingIsNotJust (trans (sym absent)
      (replace {p = \owner => lookupFiber @{ne} owner (registry first) = Just cell} same found)))

    0 go : {cut : SystemState name key value world error} -> (tail : Transitions cut final) ->
      AlignedTransitions name key world error value ne ke tail ->
      ((a : Action name key value world error) -> LocatedActionOccurrence a tail -> LocatedActionOccurrence a trace) ->
      ((n : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} n (registry cut) = Just cell ->
        result n (fiberParent cell, fiberComponent cell)) ->
      (n : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} n (registry final) = Just cell ->
      result n (fiberParent cell, fiberComponent cell)
    go NoTransitions AlignedEnd _ last = last
    go {cut} _ (AlignedStep {middle} action tag checked rest next) embed prior = go rest next
      (\a, hit => embed a (currentBirthPrependLocation name key world error value (Fired ne ke action tag checked) rest a hit))
      (rawImmutableMetadataUpdate name key world error value ne result (actionOwner action) (registry cut) (registry middle)
        (systemRegistryUpdate (applyActionLocalUpdate ne ke action cut middle tag (checkedActionProjects ne ke action cut middle tag checked)))
        inserted prior)
      where
        0 inserted : (nextCell : Fiber name key value world error) ->
          (gone : lookupFiber @{ne} (actionOwner action) (registry cut) = Nothing) ->
          registry middle = insertBinding @{ne} (actionOwner action) nextCell (registry cut) gone ->
          result (actionOwner action) (fiberParent nextCell, fiberComponent nextCell)
        inserted nextCell gone target = case rawAbsentOwnerInsertion name key world error value ne ke action cut middle tag
            (checkedActionProjects ne ke action cut middle tag checked) gone of
          (parent ** (component ** exact)) =>
            replace {p = result (actionOwner action)}
              (cong (\fiber => (fiberParent fiber, fiberComponent fiber)) (justInjective
                (trans (sym (oInsertResultLookup ne ke (actionOwner action) parent component cut middle tag
                  (replace {p = \a => applyAction @{ne} @{ke} a cut = Just (tag, middle)} exact
                    (checkedActionProjects ne ke action cut middle tag checked))))
                  (trans (cong (lookupFiber @{ne} (actionOwner action)) target)
                    (lookupInserted (actionOwner action) nextCell (registry cut) gone)))))
              (\_ => replace {p = \a => LocatedActionOccurrence a trace} exact
                (embed action (MkLocatedActionOccurrence cut middle NoTransitions (Fired ne ke action tag checked) rest Refl Refl)))

||| A unique raw birth that is still present rules out any physical remove
||| of that name: an actual remove would require one birth before and a
||| different birth to return to the registry after its deletion.
export
0 reachedResidentRejectsRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  (trace : Transitions initial final) -> AlignedTransitions name key world error value ne ke trace ->
  bindings (registry initial) = [] -> UniqueRawNameInsertions name key world error value ne ke trace ->
  (actor : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry final) = Just cell ->
  Not (LocatedActionOccurrence (ORemove actor) trace)
reachedResidentRejectsRemove {name} {key} {world} {error} {value} {ne} {ke} trace aligned empty unique actor cell finalFound
    (MkLocatedActionOccurrence before afterState prior hop tail actionExact split) =
  case alignedAppendSplit prior (MoreTransitions hop tail)
      (replace {p = AlignedTransitions name key world error value ne ke} (sym split) aligned) of
    (priorAligned, AlignedStep _ _ _ _ tailAligned) => case locateRemoval before afterState (transitionTag hop)
          (retirementAlignedLocatedRaw name key world error value ne ke trace aligned (ORemove actor) (MkLocatedActionOccurrence before afterState prior hop tail actionExact split)) of
      (old ** (oldFound, absent)) => reject old priorAligned oldFound tailAligned absent
  where
    0 locateRemoval : (start, end : SystemState name key value world error) -> (tag : RuleTag) ->
      applyAction @{ne} @{ke} (ORemove actor) start = Just (tag, end) ->
      (old : Fiber name key value world error **
        (lookupFiber @{ne} actor (registry start) = Just old, lookupFiber {world} {error} {value} @{ne} actor (registry end) = Nothing))
    locateRemoval (MkSystemState w cells) end tag raw = case removeSuccessView ne ke actor w cells tag end raw of
      MkRemoveSuccessView old found _ _ => (old ** (found, lookupDeleteSelf @{ne} actor cells))

    0 reject : (old : Fiber name key value world error) -> AlignedTransitions name key world error value ne ke prior ->
      lookupFiber @{ne} actor (registry before) = Just old -> AlignedTransitions name key world error value ne ke tail ->
      lookupFiber {world} {error} {value} @{ne} actor (registry afterState) = Nothing -> Void
    reject old earlier oldFound later absent = uniqueBirthsAcrossCutImpossible name key world error value ne ke
      (appendTransitions prior (MoreTransitions hop NoTransitions)) tail
      (replace {p = UniqueRawNameInsertions name key world error value ne ke}
        (sym (trans (appendTransitionsAssociative prior (MoreTransitions hop NoTransitions) tail) split)) unique)
      actor (fiberParent old) (fiberParent cell) (fiberComponent old) (fiberComponent cell)
      (beforeCutOccurrence name key world error value prior (MoreTransitions hop NoTransitions) _
        (rawMetadataBirthAtPrefix name key world error value ne ke prior prior NoTransitions
          (currentBirthTraceAppendEmpty name key world error value prior) earlier empty actor old oldFound))
      (reachedAbsentThenBirth tail later actor absent cell finalFound)

||| Final presence transfers to the selected word through the shared birth.
||| If the selected birth were later removed, its ID would contradict the
||| original final presence and raw birth freshness.
export
0 reachedSelectionPresentForward :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  (actor : name) -> (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry endL) = Just cell ->
  (peer : Fiber name key value world error ** lookupFiber @{ne} actor (registry endR) = Just peer)
reachedSelectionPresentForward {name} {key} {world} {error} {value} {ne} {ke} {left} {right} {ids} frame actor cell found =
  case candidateIDPeer ids (rawMetadataBirthAtPrefix name key world error value ne ke left left NoTransitions
      (currentBirthTraceAppendEmpty name key world error value left) alignedL (selectionEmpty frame) actor cell found) of
    (birth ** _ ** _) => fromBirth birth
  where
    0 alignedL : AlignedTransitions name key world error value ne ke left
    alignedL = wordAligned (physicalWordL ids)
    0 alignedR : AlignedTransitions name key world error value ne ke right
    alignedR = wordAligned (physicalWordR ids)

    0 fromBirth : LocatedActionOccurrence (OInsert actor (fiberParent cell) (fiberComponent cell)) right ->
      (peer : Fiber name key value world error ** lookupFiber @{ne} actor (registry endR) = Just peer)
    fromBirth (MkLocatedActionOccurrence before afterState prior hop tail exact split) =
      case alignedAppendSplit prior (MoreTransitions hop tail)
          (replace {p = AlignedTransitions name key world error value ne ke} (sym split) alignedR) of
        (_, AlignedStep action tag paid _ suffixAligned) => case reachedPreservedOrRemove tail suffixAligned actor
            (freshFiber (fiberComponent cell) (fiberParent cell))
            (oInsertResultLookup ne ke actor (fiberParent cell) (fiberComponent cell) before afterState tag
              (retirementAlignedLocatedRaw name key world error value ne ke right alignedR _
                (MkLocatedActionOccurrence before afterState prior (Fired ne ke action tag paid) tail exact split))) of
          Right peer => peer
          Left remove => case candidateIDPeerBack ids (replace {p = LocatedActionOccurrence (ORemove actor)} split
              (afterCutOccurrence name key world error value prior (MoreTransitions (Fired ne ke action tag paid) tail) (ORemove actor)
                (currentBirthPrependLocation name key world error value (Fired ne ke action tag paid) tail (ORemove actor) remove))) of
            (original ** _ ** _) => void (reachedResidentRejectsRemove left alignedL (selectionEmpty frame)
              (seedFresh frame) actor cell found original)

||| A present uniquely born fiber's retired bit is precisely the presence
||| of an ORetire label among the shared IDs, not its chronological position.
export
0 reachedSelectionRetired :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  (actor : name) -> (cellL, cellR : Fiber name key value world error) ->
  lookupFiber @{ne} actor (registry endL) = Just cellL -> lookupFiber @{ne} actor (registry endR) = Just cellR ->
  retired cellL = retired cellR
reachedSelectionRetired {name} {key} {world} {error} {value} {ne} {ke} {left} {right} {ids} frame actor cellL cellR foundL foundR =
  decide (retired cellL) (retired cellR) Refl Refl
  where
    0 alignedL : AlignedTransitions name key world error value ne ke left
    alignedL = wordAligned (physicalWordL ids)
    0 alignedR : AlignedTransitions name key world error value ne ke right
    alignedR = wordAligned (physicalWordR ids)

    0 decide : (bitL, bitR : Bool) -> retired cellL = bitL -> retired cellR = bitR -> retired cellL = retired cellR
    decide True True l r = trans l (sym r)
    decide False False l r = trans l (sym r)
    decide True False l r = case candidateIDPeer ids (retiredEndpointHasRetirement name key world error value ne ke left
        alignedL (selectionEmpty frame) actor cellL foundL l) of
      (peer ** _ ** _) => void (nonretiredEndpointRejectsRetirement name key world error value ne ke right alignedR
        (selectionEmpty frame) (candidateUniqueFromIDs ids (seedFresh frame)) actor cellR foundR r peer)
    decide False True l r = case candidateIDPeerBack ids (retiredEndpointHasRetirement name key world error value ne ke right
        alignedR (selectionEmpty frame) actor cellR foundR r) of
      (peer ** _ ** _) => void (nonretiredEndpointRejectsRetirement name key world error value ne ke left alignedL
        (selectionEmpty frame) (seedFresh frame) actor cellL foundL l peer)
