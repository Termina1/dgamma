module DGamma.L2R25StableControlOrder

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R18NativePassage
import DGamma.L2R23ChainWord
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

public export
retireLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Maybe name
retireLabel (ORetire child) = Just child
retireLabel _ = Nothing

||| Read BOTH complete words of the native square at the physically shared
||| split. This also exports the precise word component for a future old
||| AdmittedDistanceMove consumer without identifying function-produced runs.
export
0 readStablePassageWords : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, oldEnd, newEnd : SystemState name key value world error} ->
  {left : Transitions first oldEnd} -> {right : Transitions first newEnd} ->
  (step : NativeRootPassage name key world error value left right) ->
  (chainWord left = chainWord (passagePrefix step) ++ passageCrossed step ::
      OInsert (passageRoot step) Root (passageComponent step) :: chainWord (passageOldTail step),
   chainWord right = chainWord (passagePrefix step) ++ OInsert (passageRoot step) Root (passageComponent step) ::
      passageCrossed step :: chainWord (passageOldTail step))
readStablePassageWords {name} {key} {world} {error} {value} {first} step =
  (trans (sym (cong chainWord (passageOldSplit step)))
     (trans (pairWord (passagePrefix step) (passageOldCross step) (passageOldRoot step) (passageOldTail step))
       (cong2 (\a, b => chainWord (passagePrefix step) ++ a :: b :: chainWord (passageOldTail step))
         (passageOldCrossAction step) (passageOldRootAction step))),
   trans (sym (cong chainWord (passageNewSplit step)))
     (trans (pairWord (passagePrefix step) (passageNewRoot step) (passageNewCross step) (passageNewTail step))
       (trans (cong2 (\a, b => chainWord (passagePrefix step) ++ a :: b :: chainWord (passageNewTail step))
         (passageNewRootAction step) (passageNewCrossAction step))
         (cong (\tail => chainWord (passagePrefix step) ++ OInsert (passageRoot step) Root (passageComponent step) :: passageCrossed step :: tail)
           (sym (trans (sym (trailChainWord (passageOldTailTrail step)))
             (trans (passageTailWord step) (trailChainWord (passageNewTailTrail step)))))))))
  where
    0 pairWord : {a, b, c, d : SystemState name key value world error} ->
      (pre : Transitions first a) -> (th : Transition a b) -> (adjacent : Transition b c) -> (tail : Transitions c d) ->
      chainWord (appendTransitions pre (MoreTransitions th (MoreTransitions adjacent tail))) =
        chainWord pre ++ transitionAction th :: transitionAction adjacent :: chainWord tail
    pairWord pre (Fired ne ke a tagA checkA) (Fired nf kf b tagB checkB) tail =
      chainWordAppend pre (MoreTransitions (Fired ne ke a tagA checkA) (MoreTransitions (Fired nf kf b tagB checkB) tail))

||| Stability also holds for the delay partition: the two authenticated
||| native split words have identical Retire names in the same order.
||| The other partition is already certified by SameExternalOrchestration.
export
0 stablePathRetireOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
  {initial, boundary, first, before, ending : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {old : Transitions first before} -> {new : Transitions first ending} ->
  {from : StableSchedule ne ke owner eligible base n old} -> {to : StableSchedule ne ke owner eligible base n new} ->
  StableMotion from to -> mapMaybe retireLabel (chainWord old) = mapMaybe retireLabel (chainWord new)
stablePathRetireOrder (StableIdle run) = Refl
stablePathRetireOrder {name} {key} {world} {error} {value} (StableHop via move external endpoint one more) =
  case readStablePassageWords move of
    (oldWord, newWord) => trans (cong (mapMaybe retireLabel) oldWord)
      (trans (commuteRetire (chainWord (passagePrefix move)) (passageCrossed move) (chainWord (passageOldTail move)))
        (trans (sym (cong (mapMaybe retireLabel) newWord)) (stablePathRetireOrder more)))
  where
    0 birth : Action name key value world error
    birth = OInsert (passageRoot move) Root (passageComponent move)
    0 commuteCore : (crossed : Action name key value world error) -> (tail : List (Action name key value world error)) ->
      mapMaybe retireLabel (crossed :: birth :: tail) = mapMaybe retireLabel (birth :: crossed :: tail)
    commuteCore (ORetire _) tail = Refl
    commuteCore (ORemove _) tail = Refl
    commuteCore (OInsert _ _ _) tail = Refl
    commuteCore (LBegin _) tail = Refl
    commuteCore (LAdvance _) tail = Refl
    commuteCore (LDivert _) tail = Refl
    commuteCore (LLeave _) tail = Refl
    commuteCore (LUnload _) tail = Refl
    0 commuteRetire : (preSegment : List (Action name key value world error)) -> (crossed : Action name key value world error) ->
      (tail : List (Action name key value world error)) -> mapMaybe retireLabel (preSegment ++ crossed :: birth :: tail) =
        mapMaybe retireLabel (preSegment ++ birth :: crossed :: tail)
    commuteRetire preSegment crossed tail = trans (mapMaybeAppend retireLabel preSegment (crossed :: birth :: tail))
      (trans (cong (mapMaybe retireLabel preSegment ++) (commuteCore crossed tail))
        (sym (mapMaybeAppend retireLabel preSegment (birth :: crossed :: tail))))
