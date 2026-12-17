module DGamma.CP5ExactSeedPositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 retainedPosition : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
  {before, last : SystemState name key value world error} -> {tape : Transitions before last} ->
  {slots : List (GuardSlot name key world error value)} -> ReachedRetainedWord ne ke withdrawn site tape slots -> Nat -> Nat
retainedPosition RetainedEnd n = n
retainedPosition (RetainedSkip _ later) n = S (retainedPosition later n)
retainedPosition (RetainedTake _ _) Z = Z
retainedPosition (RetainedTake _ later) (S n) = S (retainedPosition later n)

0 positionInjective : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
  {before, last : SystemState name key value world error} -> {tape : Transitions before last} ->
  {slots : List (GuardSlot name key world error value)} -> (retained : ReachedRetainedWord ne ke withdrawn site tape slots) ->
  (a, b : Nat) -> retainedPosition retained a = retainedPosition retained b -> a = b
positionInjective RetainedEnd _ _ same = same
positionInjective (RetainedSkip _ later) a b same = positionInjective later a b (injective same)
positionInjective (RetainedTake _ _) Z Z _ = Refl
positionInjective (RetainedTake _ _) Z (S _) Refl impossible
positionInjective (RetainedTake _ _) (S _) Z Refl impossible
positionInjective (RetainedTake _ later) (S a) (S b) same = cong S (positionInjective later a b (injective same))

0 atList : {a : Type} -> Nat -> List a -> Maybe a
atList _ [] = Nothing
atList Z (x :: _) = Just x
atList (S n) (_ :: xs) = atList n xs

0 sourcePositionAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
  {before, last : SystemState name key value world error} -> {tape : Transitions before last} ->
  {slots : List (GuardSlot name key world error value)} -> (retained : ReachedRetainedWord ne ke withdrawn site tape slots) ->
  (n : Nat) -> rawClosingActionAt name key world error value (retainedPosition retained n) tape = atList n (map slotAction slots)
sourcePositionAction RetainedEnd n = Refl
sourcePositionAction (RetainedSkip _ later) n = sourcePositionAction later n
sourcePositionAction (RetainedTake {step = Fired _ _ _ _ _} _ later) Z = Refl
sourcePositionAction (RetainedTake _ later) (S n) = sourcePositionAction later n

0 checkedWordAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {before, last : SystemState name key value world error} -> {tape : Transitions before last} ->
  {acts : List (Action name key value world error)} -> CanonicalWord ne ke acts tape ->
  (n : Nat) -> atList n acts = rawClosingActionAt name key world error value n tape
checkedWordAction WordEnd _ = Refl
checkedWordAction (WordStep _ _ _ _ _) Z = Refl
checkedWordAction (WordStep _ _ _ _ later) (S n) = checkedWordAction later n

0 findSeedSourceAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, last : SystemState name key value world error} -> (tape : Transitions before last) ->
  (n : Nat) -> (action : Action name key value world error) -> rawClosingActionAt name key world error value n tape = Just action ->
  (occ : LocatedActionOccurrence action tape ** locatedActionOrdinal occ = n)
findSeedSourceAction NoTransitions _ _ missing = void (nothingIsNotJust missing)
findSeedSourceAction (MoreTransitions step@(Fired _ _ _ _ _) rest) Z action found =
  (MkLocatedActionOccurrence _ _ NoTransitions step rest (justInjective found) Refl ** Refl)
findSeedSourceAction {name} {key} {world} {error} {value} (MoreTransitions step rest) (S n) action found =
  case findSeedSourceAction rest n action found of
    (located ** exact) => (currentBirthPrependLocation name key world error value step rest action located **
      trans (currentBirthPrependOrdinal name key world error value step rest action located) (cong S exact))

||| The authentic seed has at most one insertion for each raw name. Its
||| retained slots induce an injective embedding of physical ordinals;
||| ordinary action alphabet inclusion alone would not entail freshness.
export
0 exactSeedFreshFromRetained : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {withdrawn : List name} -> {site : Nat} ->
  {before, last, start, end : SystemState name key value world error} -> {tape : Transitions before last} -> {seed : Transitions start end} ->
  {slots : List (GuardSlot name key world error value)} -> (retained : ReachedRetainedWord ne ke withdrawn site tape slots) ->
  CanonicalWord ne ke (map slotAction slots) seed -> UniqueRawNameInsertions name key world error value ne ke tape ->
  UniqueRawNameInsertions name key world error value ne ke seed
exactSeedFreshFromRetained {name} {key} {world} {error} {value} {tape} {seed} retained word fresh = MkUniqueRawNameInsertions compare
  where
    0 sourceOf : {action : Action name key value world error} -> (occ : LocatedActionOccurrence action seed) ->
      (old : LocatedActionOccurrence action tape ** locatedActionOrdinal old = retainedPosition retained (locatedActionOrdinal occ))
    sourceOf {action} occ = findSeedSourceAction tape (retainedPosition retained (locatedActionOrdinal occ)) action
      (trans (sourcePositionAction retained (locatedActionOrdinal occ))
        (trans (checkedWordAction word (locatedActionOrdinal occ)) (rawClosingActionAtLocated name key world error value seed action occ)))

    0 compare : (actor : name) -> (lp, rp : Parent name) -> (lc, rc : Component key value world error) ->
      (left : LocatedActionOccurrence (OInsert actor lp lc) seed) -> (right : LocatedActionOccurrence (OInsert actor rp rc) seed) ->
      locatedActionOrdinal left = locatedActionOrdinal right
    compare actor lp rp lc rc left right = case sourceOf left of
      (l ** oldL) => case sourceOf right of
        (r ** oldR) => positionInjective retained (locatedActionOrdinal left) (locatedActionOrdinal right)
          (trans (sym oldL) (trans (uniqueInsertionPosition fresh actor lp rp lc rc l r) oldR))
