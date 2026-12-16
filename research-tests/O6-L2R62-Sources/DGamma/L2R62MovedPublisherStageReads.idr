module DGamma.L2R62MovedPublisherStageReads

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R60PublisherOpenedPayload
import DGamma.L2R60PublisherStageRead
import DGamma.L2R62ThreePhysicalPairs
import DGamma.L2R62SameNativePairCuts
import DGamma.L2R62ForeignLookupPastPair
import DGamma.L2R62PublisherOpenRead
import DGamma.L2R62ReadPublisherStageAtFinish
import DGamma.L2R62PhysicalPublisherStageSites
import DGamma.L2R62PrematureAdvanceRejects

%default total
%unbound_implicits off

||| Read both actual Finish iterators on the moved physical telescope.
||| The same Root4 cut correctly rejects advance before its own Begin.
||| These are native iterator/guard observations, not equation (55).
export
0 movedPublisherStageReads : {0 first, cut, end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tail : Transitions cut end} -> (base : Transitions first cut) ->
  (five : PublishedRootLife 5 False cut) ->
  (0 openedFive : lookupFiber @{fst fixtureDictionaries} 5 (registry (pubOpened five)) = Just (publisherOpenedCell False)) ->
  (0 freshFour : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd five)) = Just (freshFiber (publishingRoot True) Root)) ->
  (pairs : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 tail) ->
  (PublisherStageRead (appendTransitions base tail) 5 False,
   PublisherStageRead (appendTransitions base tail) 4 True,
   checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 4) (secondFinish pairs) = Nothing)
movedPublisherStageReads {cut} {end} base five openedFive freshFour pairs = case physicalPublisherStageSites base pairs of
  (atFive, atFour) =>
    (readPublisherStageAtFinish 5 False (firstOpen pairs) (firstFinish pairs) (firstFinishChecked pairs) atFive fiveAtCut,
     readPublisherStageAtFinish 4 True (thirdOpen pairs) end (thirdFinishChecked pairs) atFour
       (publisherOpenRead 4 True (secondFinish pairs) (thirdOpen pairs) fourAtCut (thirdBeginChecked pairs)),
     prematureAdvanceRejects (fst fixtureDictionaries) (snd fixtureDictionaries) 4 Root (publishingRoot True) (secondFinish pairs) fourAtCut)
  where
    0 sameFive : (pubOpened five = firstOpen pairs, pubEnd five = firstFinish pairs)
    sameFive = sameNativePairCuts (fst fixtureDictionaries) (snd fixtureDictionaries) 5 cut
      (pubOpened five) (firstOpen pairs) (pubEnd five) (firstFinish pairs)
      (pubBegan five) (firstBeginChecked pairs) (pubFinished five) (firstFinishChecked pairs)

    0 fiveAtCut : lookupFiber @{fst fixtureDictionaries} 5 (registry (firstOpen pairs)) = Just (publisherOpenedCell False)
    fiveAtCut = replace {p = \x => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 5 (registry x) = Just (publisherOpenedCell False)} (fst sameFive) openedFive

    0 apart : Not (the Nat 4 = 3)
    apart Refl impossible

    0 fourAtCut : lookupFiber @{fst fixtureDictionaries} 4 (registry (secondFinish pairs)) = Just (freshFiber (publishingRoot True) Root)
    fourAtCut = trans (snd (foreignLookupPastPair (fst fixtureDictionaries) (snd fixtureDictionaries) 4 3 apart
      (firstFinish pairs) (secondOpen pairs) (secondFinish pairs) (secondBeginChecked pairs) (secondFinishChecked pairs)))
      (replace {p = \x => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 4 (registry x) = Just (freshFiber (publishingRoot True) Root)} (snd sameFive) freshFour)
