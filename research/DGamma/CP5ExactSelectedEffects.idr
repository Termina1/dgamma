module DGamma.CP5ExactSelectedEffects

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalGuardSearch
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactLicensedSearch
import DGamma.CP5ExactOwnerComparison
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalInventory
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ExactSelectedPrograms
import DGamma.CP5L3R62Inventory
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared paper-state coordinates for two verified same-namespace tapes.
||| The paper family need only model the finitely checked prefixes, not a
||| hypothetical native step at a cut where its own guard has failed.
public export
record ExactSelectedRealization {name, key, world, error, gamma : Type} {value : key -> Type}
  {ne : DecEq name} {ke : DecEq key}
  {initial, finalL, finalR : SystemState name key value world error}
  {left : Transitions initial finalL} {right : Transitions initial finalR} {sl, sr : name -> Type}
  {el : (actor : name) -> sl actor -> EffFn gamma} {er : (actor : name) -> sr actor -> EffFn gamma}
  (ml : ExactPhysicalRealization ne ke left sl el) (mr : ExactPhysicalRealization ne ke right sr er) where
  constructor MkExactSelectedRealization
  selectedObservationL : ExactPhysicalObservation ml
  selectedObservationR : ExactPhysicalObservation mr
  0 selectedLawsL : ExactIteratorPairwise name gamma sl el
  0 selectedLawsR : ExactIteratorPairwise name gamma sr er
  0 sameSelectedCursor : ExactCursorCompatible identityNameBijection ml mr
  0 sameSelectedOrigin : encodePhysical ml initial = encodePhysical mr initial
  0 sameSelectedCoordinates : (g : gamma) -> EffectStateRelated ke (observePhysical selectedObservationL g) (observePhysical selectedObservationR g)

||| Exact effects of the same actually selected tape, derived from its
||| shared indexed occurrences and full paper Def. 19. Program agreement
||| follows from real births and quiet Active cursors, not endpoint matches.
export
0 exactSelectedEndpointEffects :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (ids : NativeCandidateIDs ne ke left right) -> UniqueRawNameInsertions name key world error value ne ke left ->
  (0 empty : bindings (registry initial) = []) ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  quiet @{ne} @{ke} finalL = True -> quiet @{ne} @{ke} finalR = True ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) -> ExactSelectedRealization ml mr ->
  EffectStateRelated ke (projectEffectState @{ne} finalL) (projectEffectState @{ne} finalR)
exactSelectedEndpointEffects {ne} {ke} {initial} {finalL} {finalR} {left} {right} ids unique empty safeL safeR quietL quietR
    {sl} {sr} {el} {er} ml mr relation =
  case exactOriginalInventory ne ke left empty (wordAligned (physicalWordL ids)) ml (selectedObservationL relation) (selectedLawsL relation) of
    (wl ** (il, reachedL)) => case exactOriginalInventory ne ke right empty (wordAligned (physicalWordR ids)) mr
        (selectedObservationR relation) (selectedLawsR relation) of
      (wr ** (ir, reachedR)) => case exactFoldPhysicalPrefix ml (selectedLawsL relation) (prefixPlan il) of
        (witnessedL, readL) => case exactFoldPhysicalPrefix mr (selectedLawsR relation) (prefixPlan ir) of
          (witnessedR, readR) =>
            let 0 same = exactCompareOwnerWords ne identityNameBijection (selectedLawsL relation) (selectedLawsR relation)
                  (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
                  (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr) witnessedL
                  (replace {p = WitnessedLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)}
                    (sym (sameSelectedOrigin relation)) witnessedR)
                  (exactSelectedPrograms ids unique empty safeL safeR quietL quietR ml mr (sameSelectedCursor relation) il ir)
                0 ends = trans (sym readL) (trans same (trans (cong (runExactLetters er
                  (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)) (sameSelectedOrigin relation)) readR))
                0 fromL = observeReached (selectedObservationL relation) reachedL
                0 fromR = observeReached (selectedObservationR relation) reachedR
                0 mapped = sameSelectedCoordinates relation (encodePhysical ml finalL) in
              MkEffectStateRelated
                (trans (ambientExact fromL) (trans (ambientExact mapped)
                  (trans (cong (effectAmbient . observePhysical (selectedObservationR relation)) ends) (sym (ambientExact fromR)))))
                (\actor => trans (tablesExact fromL actor) (trans (tablesExact mapped actor)
                  (trans (cong (\g => bindings (effectTables (observePhysical (selectedObservationR relation) g) actor)) ends)
                    (sym (tablesExact fromR actor)))))

||| Normalize an already decoded physical seed and observe the effect of
||| the exact winner. The model provider may use the checked tape and its
||| located letters, but is never asked to realize a rejected order. Seed
||| construction (closing-episode deletion) is a separate obligation.
export
0 exactNormalizeLicensedSeed :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {seed : Transitions initial final} ->
  {edge : Nat -> Nat -> Bool} -> {rank : Nat -> Nat} -> {label : Nat -> Action name key value world error} ->
  {permits : (id : Nat) -> ActionCatalogEntries protocol (label id)} -> {roster : List Nat} ->
  (source : ReachedLicensedSeed ne ke protocol seed edge rank label permits roster) ->
  UniqueRawNameInsertions name key world error value ne ke seed ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke seed sl el) ->
  ({0 end : SystemState name key value world error} -> (selected : Transitions initial end) ->
    (ids : NativeCandidateIDs ne ke seed selected) -> cursorWordSafe (physicalWordR ids) = True ->
    (mr : ExactPhysicalRealization ne ke selected sr er ** ExactSelectedRealization ml mr)) ->
  (least : LeastCheckedWord rank (LicensedGuardWord name key world error value protocol ne ke initial edge label)
    (checkLicensedGuardCandidate ne ke protocol initial (seedEmptyOrigin source) edge label permits) (allOccurrenceOrders roster) **
    (NativeCandidateIDs ne ke seed (certifiedTrace (reachedSelectionExecution (selectedWitness least))),
     EffectStateRelated ke (projectEffectState @{ne} final)
       (projectEffectState @{ne} (certifiedFinal (reachedSelectionExecution (selectedWitness least))))))
exactNormalizeLicensedSeed source unique ml realize = case normalizeReachedLicensedSeed source of
  (best ** ids ** (safeL, safeR)) => case realize (certifiedTrace (reachedSelectionExecution (selectedWitness best))) ids safeR of
    (mr ** coherent) => (best ** (ids, exactSelectedEndpointEffects ids unique (seedEmptyOrigin source) safeL safeR
       (seedQuiet source) (quietResult (nativeGuardWord (selectedWitness best))) ml mr coherent))
