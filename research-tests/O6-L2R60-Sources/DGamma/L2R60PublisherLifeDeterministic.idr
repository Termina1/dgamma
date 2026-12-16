module DGamma.L2R60PublisherLifeDeterministic

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| Equality of checked native endpoints from an equal predecessor, not
||| proof irrelevance or equality of the PublishedRootLife records.
export
0 publisherLifeEndDeterministic : {actor : Nat} -> {key : Bool} ->
  {from, again : SystemState Nat Bool (\_ => Unit) Unit String} -> (0 same : from = again) ->
  (old : PublishedRootLife actor key from) -> (new : PublishedRootLife actor key again) -> pubEnd old = pubEnd new
publisherLifeEndDeterministic {actor} same old new =
  cong snd (justInjective (trans (sym (replace {p = finishAt} openedSame (pubFinished old))) (pubFinished new)))
  where
    0 beginAt : SystemState Nat Bool (\_ => Unit) Unit String -> Type
    beginAt state = checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin actor) state =
      Just (LBeginTag, pubOpened old)

    0 openedSame : pubOpened old = pubOpened new
    openedSame = cong snd (justInjective (trans (sym (replace {p = beginAt} same (pubBegan old))) (pubBegan new)))

    0 finishAt : SystemState Nat Bool (\_ => Unit) Unit String -> Type
    finishAt state = checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance actor) state =
      Just (LFinishTag, pubEnd old)
