module DGamma.CP5ExactSelectedPrograms

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerComparison
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionOwners
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R63QuietSelected
import DGamma.CP5L3R64ActiveSelectionProgram
import DGamma.CP5L3R64ProgramWord
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Effects
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

0 safeWordKeepsInstalled : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, final : SystemState name key value world error} ->
  {tape : Transitions first final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  installedAt @{ne} actor first = True -> installedAt @{ne} actor final = True
safeWordKeepsInstalled actor WordEnd _ installed = installed
safeWordKeepsInstalled {ne} {ke} {first} actor (WordStep {middle} action tag checked _ tail) safe installed =
  safeWordKeepsInstalled actor tail (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe tail) safe)
    (case installationEvolutionStep ne ke actor action tag first middle checked of
      RemainedInstalled _ remains => remains
      RemainedUninstalled absent _ => void (uninhabited (trans (sym absent) installed))
      OpenedInstallation => snd (snd (lBeginBoundary ne ke actor first middle LBeginTag checked))
      ClosedInstallation => void (uninhabited (boolAndLeft False (cursorWordSafe tail) safe)))

||| A chosen LAdvance belongs to a final Active row in every cursor-safe
||| quiet execution, including a literal empty-program L-Finish.
0 quietAfterPhysicalAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {first, final, before, afterState : SystemState name key value world error} ->
  {tape : Transitions first final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  {hop : Transition before afterState} -> OccursIn hop tape -> transitionAction hop = LAdvance actor ->
  installedAt @{ne} actor final = True
quietAfterPhysicalAdvance {ne} {ke} {first} actor (WordStep {middle} (LAdvance actor) tag checked _ tail) safe OccursHere Refl =
  safeWordKeepsInstalled actor tail (boolAndRight (cursorSafeLabel (LAdvance actor) tag) (cursorWordSafe tail) safe) remains
  where
    0 remains : installedAt @{ne} actor middle = True
    remains = case installationEvolutionStep ne ke actor (LAdvance actor) tag first middle checked of
      RemainedInstalled _ live => live
      RemainedUninstalled absent _ => void (uninhabited (trans (sym absent) (lAdvanceStartsInstalled ne ke actor first middle tag
        (checkedActionProjects ne ke (LAdvance actor) first middle tag checked))))
quietAfterPhysicalAdvance actor (WordStep action tag checked _ tail) safe (OccursLater later) exact =
  quietAfterPhysicalAdvance actor tail (boolAndRight (cursorSafeLabel action tag) (cursorWordSafe tail) safe) later exact
quietAfterPhysicalAdvance _ WordEnd _ at _ = void (noOccurrenceInEmpty at)

0 quietInstalledRow : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (s : SystemState name key value world error) -> (actor : name) ->
  quiet @{ne} @{ke} s = True -> installedAt @{ne} actor s = True -> L3R65ActiveRow ne s actor
quietInstalledRow {name} {key} {world} {error} {value} ne ke s actor settled live = readFiber (lookupFiber @{ne} actor (registry s)) Refl
  where
    0 seeLife : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry s) = Just cell ->
      installed (fiberLifecycle cell) = True -> L3R65ActiveRow ne s actor
    seeLife (MkFiber component parent bit table (Active undo view)) seen _ = MkL3R65ActiveRow component parent bit table undo view seen
    seeLife (MkFiber _ _ _ _ (Inactive _)) _ Refl impossible
    seeLife cell@(MkFiber _ _ _ _ (Reloading _ _ _)) seen _ = case quietFiberFromState ne ke s settled actor cell seen of Refl impossible
    seeLife cell@(MkFiber _ _ _ _ (Unloading _ _ _)) seen _ = case quietFiberFromState ne ke s settled actor cell seen of Refl impossible

    0 readFiber : (maybe : Maybe (Fiber name key value world error)) -> lookupFiber @{ne} actor (registry s) = maybe -> L3R65ActiveRow ne s actor
    readFiber Nothing seen = void (uninhabited (trans (sym (installedAtMissing ne actor s Nothing seen Refl)) live))
    readFiber (Just cell) seen = seeLife cell seen (trans (sym (installedAtFound ne actor s cell seen)) live)

export
0 selectedAdvanceActive : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, final : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {actions : List (Action name key value world error)} ->
  (actor : name) -> (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True ->
  quiet @{ne} @{ke} final = True -> LocatedActionOccurrence (LAdvance actor) tape -> L3R65ActiveRow ne final actor
selectedAdvanceActive {ne} {ke} {final} {tape} actor word safe settled at = quietInstalledRow ne ke final actor settled
  (quietAfterPhysicalAdvance actor word safe
    (replace {p = OccursIn (locatedTransition at)} (actionOccurrenceDecomposition at)
      (l3r51OccursAfterAppend (beforeActionOccurrence at) (MoreTransitions (locatedTransition at) (afterActionOccurrence at)) OccursHere))
    (locatedAction at))

0 matchedComponentFromBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  NativeCandidateIDs ne ke left right -> UniqueRawNameInsertions name key world error value ne ke right ->
  bindings (registry initial) = [] -> AlignedTransitions name key world error value ne ke left ->
  AlignedTransitions name key world error value ne ke right ->
  (actor : name) -> (rowL : L3R65ActiveRow ne finalL actor) -> (rowR : L3R65ActiveRow ne finalR actor) ->
  activeComponent rowL = activeComponent rowR
matchedComponentFromBirth {name} {key} {world} {error} {value} {ne} {ke} {initial} {left} {right}
    ids unique empty alignedL alignedR actor
    (MkL3R65ActiveRow compL pL bL tL uL vL foundL) (MkL3R65ActiveRow compR pR bR tR uR vR foundR) =
  case rawComponentBirthInvariant name key world error value ne ke left left alignedL (\_, at => at)
      (\owner, fiber, seen => void (originMissing initial empty owner fiber seen))
      actor (MkFiber compL pL bL tL (Active uL vL)) foundL of
    (birthParentL ** birthL) => case rawComponentBirthInvariant name key world error value ne ke right right alignedR (\_, at => at)
        (\owner, fiber, seen => void (originMissing initial empty owner fiber seen))
        actor (MkFiber compR pR bR tR (Active uR vR)) foundR of
      (birthParentR ** birthR) => case candidateIDPeer ids birthL of
        (copied ** _ ** _) => cong snd (uniqueRawBirthMetadata name key world error value ne ke right unique
          actor birthParentL birthParentR compL compR copied birthR)
  where
    0 originMissing : (s : SystemState name key value world error) -> bindings (registry s) = [] ->
      (n : name) -> (f : Fiber name key value world error) -> lookupFiber @{ne} n (registry s) = Just f -> Void
    originMissing (MkSystemState _ (MkCoeffectContext [] _)) _ _ _ Refl impossible
    originMissing (MkSystemState _ (MkCoeffectContext (_ :: _) _)) Refl _ _ _ impossible

0 headIsAdvance : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {actor : name} -> {head : L3R61Forward tape} -> {word, rest, complement : List (L3R61Forward tape)} ->
  L3R61Partition actor word (head :: rest) complement -> LocatedActionOccurrence (LAdvance actor) tape
headIsAdvance {name} {key} {world} {error} {value} {head} part = case fst (l3r61PartitionOwners part) of
  same :: _ => replace {p = \n => LocatedActionOccurrence (the (Action name key value world error) (LAdvance n)) tape}
    same (forwardOccurrence head)

||| Surviving programs of a cursor-safe source and a selected legal
||| permutation are read from their actual Active rows. One shared Advance
||| occurrence suffices to find both rows; raw uniqueness authenticates
||| the two current components by the literal birth transported by IDs.
export
0 exactSelectedPrograms :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  (ids : NativeCandidateIDs ne ke left right) -> UniqueRawNameInsertions name key world error value ne ke left ->
  (0 empty : bindings (registry initial) = []) ->
  cursorWordSafe (physicalWordL ids) = True -> cursorWordSafe (physicalWordR ids) = True ->
  quiet @{ne} @{ke} finalL = True -> quiet @{ne} @{ke} finalR = True ->
  {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactCursorCompatible identityNameBijection ml mr ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R62Inventory ne ke left left wl -> L3R62Inventory ne ke right right wr ->
  ExactOwnerAgreement ne identityNameBijection el er
    (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
    (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)
exactSelectedPrograms {ne} {ke} {finalL} {finalR} {left} {right} ids unique empty safeL safeR quietL quietR
    {sl} {sr} {el} {er} ml mr coherent {wl} {wr} il ir actor =
  case actorInventory il actor of
    (ol ** cl ** (partL, _)) => case actorInventory ir actor of
      (orR ** cr ** (partR, _)) => combine ol orR partL partR
  where
    0 compareSelected : {ol : List (L3R61Forward left)} -> {orR : List (L3R61Forward right)} ->
      {cl : List (L3R61Forward left)} -> {cr : List (L3R61Forward right)} ->
      L3R61Partition actor wl ol cl -> L3R61Partition actor wr orR cr ->
      (rowL : L3R65ActiveRow ne finalL actor) -> (rowR : L3R65ActiveRow ne finalR actor) ->
      (length (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) =
        length (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR),
       (s : gamma) -> runExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) s =
        runExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR) s)
    compareSelected {orR} partL partR rowL rowR =
      exactPhysicalProgramEffects identityNameBijection ml mr coherent actor
        (l3r64ActiveSelectionProgram ne ke actor empty (wordAligned (physicalWordL ids)) il partL (activeLookup rowL))
        (replace {p = \component => L3R64ProgramWord ne ke actor component (componentProgram component) [] orR}
          (sym (matchedComponentFromBirth ids (candidateUniqueFromIDs ids unique) empty (wordAligned (physicalWordL ids))
            (wordAligned (physicalWordR ids)) actor rowL rowR))
          (l3r64ActiveSelectionProgram ne ke actor empty (wordAligned (physicalWordR ids)) ir partR (activeLookup rowR)))

    0 combine : (ol : List (L3R61Forward left)) -> (orR : List (L3R61Forward right)) ->
      {cl : List (L3R61Forward left)} -> {cr : List (L3R61Forward right)} ->
      L3R61Partition actor wl ol cl -> L3R61Partition actor wr orR cr ->
      ExactOwnerAgreementAt ne identityNameBijection el er
        (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
        (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr) actor
    combine ol orR partL partR =
      rewrite exactPhysicalSelection {stage = sl} ne actor (encodePhysical ml) (stageAtPhysical ml) {word = wl} {selected = ol} partL in
      rewrite exactPhysicalSelection {stage = sr} ne actor (encodePhysical mr) (stageAtPhysical mr) {word = wr} {selected = orR} partR in
      compareShapes ol orR partL partR
      where
        0 compareShapes : (ol : List (L3R61Forward left)) -> (orR : List (L3R61Forward right)) ->
          {cl : List (L3R61Forward left)} -> {cr : List (L3R61Forward right)} ->
          L3R61Partition actor wl ol cl -> L3R61Partition actor wr orR cr ->
          (length (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) =
            length (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR),
           (s : gamma) -> runExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ol) s =
            runExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) orR) s)
        compareShapes [] [] _ _ = (Refl, \_ => Refl)
        compareShapes (_ :: _) _ partL partR =
          case candidateIDPeer ids (headIsAdvance partL) of
            (peer ** _ ** _) => compareSelected partL partR
              (selectedAdvanceActive actor (physicalWordL ids) safeL quietL (headIsAdvance partL))
              (selectedAdvanceActive actor (physicalWordR ids) safeR quietR peer)
        compareShapes [] (_ :: _) partL partR =
          case candidateIDPeerBack ids (headIsAdvance partR) of
            (peer ** _ ** _) => compareSelected partL partR
              (selectedAdvanceActive actor (physicalWordL ids) safeL quietL peer)
              (selectedAdvanceActive actor (physicalWordR ids) safeR quietR (headIsAdvance partR))
