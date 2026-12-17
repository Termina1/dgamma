module DGamma.CP5ReachedProjectionPositions

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedProjectionCopied
import DGamma.CP5ReachedProjectionTape
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Position embedding supplied by the actual copied occurrence spine.
public export
0 copiedPosition :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, final, start, end : SystemState name key value world error} -> {tape : Transitions before final} -> {seed : Transitions start end} ->
  CopiedReachedTape ne ke tape seed -> Nat -> Nat
copiedPosition CopiedEnd n = n
copiedPosition (CopiedSkip copied) n = S (copiedPosition copied n)
copiedPosition (CopiedTake _ _ _ _ _ _ _) Z = Z
copiedPosition (CopiedTake _ _ _ _ _ _ copied) (S n) = S (copiedPosition copied n)

export
0 copiedPositionInjective :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, final, start, end : SystemState name key value world error} -> {tape : Transitions before final} -> {seed : Transitions start end} ->
  (copied : CopiedReachedTape ne ke tape seed) -> (a, b : Nat) -> copiedPosition copied a = copiedPosition copied b -> a = b
copiedPositionInjective CopiedEnd _ _ same = same
copiedPositionInjective (CopiedSkip copied) a b same = copiedPositionInjective copied a b (injective same)
copiedPositionInjective (CopiedTake _ _ _ _ _ _ _) Z Z _ = Refl
copiedPositionInjective (CopiedTake _ _ _ _ _ _ _) Z (S _) Refl impossible
copiedPositionInjective (CopiedTake _ _ _ _ _ _ _) (S _) Z Refl impossible
copiedPositionInjective (CopiedTake _ _ _ _ _ _ copied) (S a) (S b) same = cong S (copiedPositionInjective copied a b (injective same))

export
0 copiedPositionsOrdered :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, final, start, end : SystemState name key value world error} -> {tape : Transitions before final} -> {seed : Transitions start end} ->
  (copied : CopiedReachedTape ne ke tape seed) -> (a, b : Nat) -> LT a b -> LT (copiedPosition copied a) (copiedPosition copied b)
copiedPositionsOrdered CopiedEnd _ _ smaller = smaller
copiedPositionsOrdered (CopiedSkip copied) a b smaller = LTESucc (copiedPositionsOrdered copied a b smaller)
copiedPositionsOrdered (CopiedTake _ _ _ _ _ _ _) _ Z smaller = void (succNotLTEzero smaller)
copiedPositionsOrdered (CopiedTake _ _ _ _ _ _ _) Z (S _) _ = LTESucc LTEZero
copiedPositionsOrdered (CopiedTake _ _ _ _ _ _ copied) (S a) (S b) smaller =
  LTESucc (copiedPositionsOrdered copied a b (fromLteSucc smaller))

export
0 copiedActionReads :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, final, start, end : SystemState name key value world error} -> {tape : Transitions before final} -> {seed : Transitions start end} ->
  (copied : CopiedReachedTape ne ke tape seed) -> (n : Nat) ->
  rawClosingActionAt name key world error value (copiedPosition copied n) tape = rawClosingActionAt name key world error value n seed
copiedActionReads CopiedEnd _ = Refl
copiedActionReads (CopiedSkip copied) n = copiedActionReads copied n
copiedActionReads (CopiedTake _ _ _ _ _ _ _) Z = Refl
copiedActionReads (CopiedTake _ _ _ _ _ _ copied) (S n) = copiedActionReads copied n

export
0 locateRawAction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, final : SystemState name key value world error} -> (tape : Transitions before final) ->
  (n : Nat) -> (action : Action name key value world error) -> rawClosingActionAt name key world error value n tape = Just action ->
  (loc : LocatedActionOccurrence action tape ** locatedActionOrdinal loc = n)
locateRawAction NoTransitions _ _ missing = void (nothingIsNotJust missing)
locateRawAction (MoreTransitions step@(Fired _ _ _ _ _) rest) Z action found = (MkLocatedActionOccurrence _ _ NoTransitions step rest (justInjective found) Refl ** Refl)
locateRawAction {name} {key} {world} {error} {value} (MoreTransitions step rest) (S n) action found =
  case locateRawAction rest n action found of
    (located ** exact) => (currentBirthPrependLocation name key world error value step rest action located **
      trans (currentBirthPrependOrdinal name key world error value step rest action located) (cong S exact))

||| No two physical projected birth IDs can name the same actor: the
||| ordinal embedding is injective and both sites originate on one tape.
export
0 projectedFreshNames :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {before, final, start, end : SystemState name key value world error} -> {tape : Transitions before final} -> {seed : Transitions start end} ->
  CopiedReachedTape ne ke tape seed -> UniqueRawNameInsertions name key world error value ne ke tape ->
  UniqueRawNameInsertions name key world error value ne ke seed
projectedFreshNames {name} {key} {world} {error} {value} {tape} {seed} copied fresh = MkUniqueRawNameInsertions compare
  where
    0 compare : (actor : name) -> (pa, pb : Parent name) -> (ca, cb : Component key value world error) ->
      (a : LocatedActionOccurrence (OInsert actor pa ca) seed) -> (b : LocatedActionOccurrence (OInsert actor pb cb) seed) ->
      locatedActionOrdinal a = locatedActionOrdinal b
    compare actor pa pb ca cb a b =
      case locateRawAction tape (copiedPosition copied (locatedActionOrdinal a)) (OInsert actor pa ca)
          (trans (copiedActionReads copied (locatedActionOrdinal a)) (rawClosingActionAtLocated name key world error value seed _ a)) of
        (oldA ** sameA) => case locateRawAction tape (copiedPosition copied (locatedActionOrdinal b)) (OInsert actor pb cb)
            (trans (copiedActionReads copied (locatedActionOrdinal b)) (rawClosingActionAtLocated name key world error value seed _ b)) of
          (oldB ** sameB) => copiedPositionInjective copied (locatedActionOrdinal a) (locatedActionOrdinal b)
            (trans (sym sameA) (trans (uniqueInsertionPosition fresh actor pa pb ca cb oldA oldB) sameB))

export
0 reachedProjectionFresh :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} -> {initial, final : SystemState name key value world error} ->
  {original : Transitions initial final} -> {withdrawn : List name} ->
  ReachedTapeData ne ke protocol original -> (seed : ReachedProjectionTape ne ke protocol withdrawn Z original initial) ->
  UniqueRawNameInsertions name key world error value ne ke (projectedTape seed)
reachedProjectionFresh physical seed = projectedFreshNames (projectedCopiedTape seed) (reachedFresh physical)
