module DGamma.R249ScanGenerationStableTails

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Scan both native suffixes independently. Absence of insert and remove
||| preserves each live map, but the scanner still computes each side's
||| parent activation history. Surviving generation trees need not compare
||| those activation words, and no whole-suffix lifecycle grammar is needed.
public export
0 r249ScanGenerationStableTails :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (leftOrdinal, rightOrdinal : Nat) -> (leftIndex, rightIndex : RegistrationIndexState name) ->
  ((offset : Nat) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    rawClosingActionAt name key world error value offset left = Just (OInsert actor parent component) -> Void) ->
  ((offset : Nat) -> (actor : name) -> rawClosingActionAt name key world error value offset left = Just (ORemove actor) -> Void) ->
  ((offset : Nat) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    rawClosingActionAt name key world error value offset right = Just (OInsert actor parent component) -> Void) ->
  ((offset : Nat) -> (actor : name) -> rawClosingActionAt name key world error value offset right = Just (ORemove actor) -> Void) ->
  (leftResult : RegistrationIndexState name ** rightResult : RegistrationIndexState name **
    (RegistrationTraceCorrespondence nameEq identityRegistrationGenerationBijection leftOrdinal leftIndex left leftResult
      rightOrdinal rightIndex right rightResult [] [],
     indexedLiveGenerations leftResult = indexedLiveGenerations leftIndex,
     indexedLiveGenerations rightResult = indexedLiveGenerations rightIndex,
     ExternalRootBirthCorrespondence identityRegistrationGenerationBijection leftOrdinal left rightOrdinal right))
r249ScanGenerationStableTails {name} {key} {world} {error} {value} nameEq left right leftOrdinal rightOrdinal leftIndex rightIndex leftInsert leftRemove rightInsert rightRemove =
  scanLeft left leftOrdinal leftIndex leftInsert leftRemove
  where
    0 laws : (ordinal : Nat) -> (index : RegistrationIndexState name) -> (action : Action name key value world error) ->
      ((actor : name) -> (parent : Parent name) -> (component : Component key value world error) -> action = OInsert actor parent component -> Void) ->
      ((actor : name) -> action = ORemove actor -> Void) ->
      (isGeneratedRegistrationAction action = False, isExternalRootBirthAction action = False,
       indexedLiveGenerations (advanceRegistrationIndex @{nameEq} ordinal action index) = indexedLiveGenerations index)
    laws ordinal index (OInsert actor parent component) noInsert noRemove = void (noInsert actor parent component Refl)
    laws ordinal index (ORemove actor) noInsert noRemove = void (noRemove actor Refl)
    laws ordinal index (ORetire actor) noInsert noRemove = (Refl, Refl, Refl)
    laws ordinal index (LAdvance actor) noInsert noRemove = (Refl, Refl, Refl)
    laws ordinal index (LDivert actor) noInsert noRemove = (Refl, Refl, Refl)
    laws ordinal index (LLeave actor) noInsert noRemove = (Refl, Refl, Refl)
    laws ordinal (MkRegistrationIndexState _ _ _ _) (LUnload actor) noInsert noRemove = (Refl, Refl, Refl)
    laws ordinal (MkRegistrationIndexState live activations counts deleted) (LBegin actor) noInsert noRemove =
      (Refl, Refl, inspect (lookupCurrentGeneration @{nameEq} actor live) Refl)
      where
        0 inspect : (seen : Maybe (RegistrationGeneration name)) -> lookupCurrentGeneration @{nameEq} actor live = seen ->
          indexedLiveGenerations (advanceRegistrationIndex @{nameEq} ordinal (the (Action name key value world error) (LBegin actor))
            (MkRegistrationIndexState live activations counts deleted)) = live
        inspect Nothing seen = rewrite seen in Refl
        inspect (Just found) seen = rewrite seen in Refl

    0 scanRight : {endLeft, beginRight, endRight : SystemState name key value world error} ->
      (lOrdinal : Nat) -> (lIndex : RegistrationIndexState name) -> (tail : Transitions beginRight endRight) ->
      (ordinal : Nat) -> (index : RegistrationIndexState name) ->
      ((offset : Nat) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
        rawClosingActionAt name key world error value offset tail = Just (OInsert actor parent component) -> Void) ->
      ((offset : Nat) -> (actor : name) -> rawClosingActionAt name key world error value offset tail = Just (ORemove actor) -> Void) ->
      (result : RegistrationIndexState name **
       (RegistrationTraceCorrespondence nameEq identityRegistrationGenerationBijection lOrdinal lIndex
          (NoTransitions {state = endLeft}) lIndex ordinal index tail result [] [],
        indexedLiveGenerations result = indexedLiveGenerations index,
        ExternalRootBirthCorrespondence identityRegistrationGenerationBijection lOrdinal (NoTransitions {state = endLeft}) ordinal tail))
    scanRight lOrdinal lIndex NoTransitions ordinal index noInsert noRemove =
      (index ** (RegistrationCorrespondenceEnd, Refl, ExternalRootBirthCorrespondenceEnd))
    scanRight lOrdinal lIndex (MoreTransitions (Fired ne ke request tag checked) rest) ordinal index noInsert noRemove =
      case laws ordinal index request (\actor, parent, component, exact => noInsert Z actor parent component (cong Just exact))
        (\actor, exact => noRemove Z actor (cong Just exact)) of
        (nonGenerated, nonRoot, unchanged) =>
          case scanRight lOrdinal lIndex rest (S ordinal) (advanceRegistrationIndex @{nameEq} ordinal request index)
            (\offset, actor, parent, component, read => noInsert (S offset) actor parent component read)
            (\offset, actor, read => noRemove (S offset) actor read) of
            (result ** (tree, live, roots)) =>
              (result ** (SkipRightNonRegistration request _ rest Refl nonGenerated tree,
                trans live unchanged, SkipRightNonExternalRootBirth request _ rest Refl nonRoot roots))

    0 scanLeft : {beginLeft, endLeft : SystemState name key value world error} ->
      (tail : Transitions beginLeft endLeft) -> (ordinal : Nat) -> (index : RegistrationIndexState name) ->
      ((offset : Nat) -> (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
        rawClosingActionAt name key world error value offset tail = Just (OInsert actor parent component) -> Void) ->
      ((offset : Nat) -> (actor : name) -> rawClosingActionAt name key world error value offset tail = Just (ORemove actor) -> Void) ->
      (leftResult : RegistrationIndexState name ** rightResult : RegistrationIndexState name **
        (RegistrationTraceCorrespondence nameEq identityRegistrationGenerationBijection ordinal index tail leftResult
          rightOrdinal rightIndex right rightResult [] [],
         indexedLiveGenerations leftResult = indexedLiveGenerations index,
         indexedLiveGenerations rightResult = indexedLiveGenerations rightIndex,
         ExternalRootBirthCorrespondence identityRegistrationGenerationBijection ordinal tail rightOrdinal right))
    scanLeft {endLeft} NoTransitions ordinal index noInsert noRemove =
      case scanRight {endLeft} ordinal index right rightOrdinal rightIndex rightInsert rightRemove of
        (rightResult ** (tree, live, roots)) => (index ** rightResult ** (tree, Refl, live, roots))
    scanLeft (MoreTransitions (Fired ne ke request tag checked) rest) ordinal index noInsert noRemove =
      case laws ordinal index request (\actor, parent, component, exact => noInsert Z actor parent component (cong Just exact))
        (\actor, exact => noRemove Z actor (cong Just exact)) of
        (nonGenerated, nonRoot, unchanged) =>
          case scanLeft rest (S ordinal) (advanceRegistrationIndex @{nameEq} ordinal request index)
            (\offset, actor, parent, component, read => noInsert (S offset) actor parent component read)
            (\offset, actor, read => noRemove (S offset) actor read) of
            (leftResult ** rightResult ** (tree, liveL, liveR, roots)) =>
              (leftResult ** rightResult ** (SkipLeftNonRegistration request _ rest Refl nonGenerated tree,
                trans liveL unchanged, liveR, SkipLeftNonExternalRootBirth request _ rest Refl nonRoot roots))
