module DGamma.L2R70SkipPublication

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R54PublicationTape
import DGamma.L2R70LifecycleInternal

%default total
%unbound_implicits off

||| Skip precisely the checked Begin and Finish on one branch. No
||| comparison of publication states, callbacks or witnesses is required.
export
0 skipPublication : {0 start, end, otherStart, otherEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) ->
  (tail : Transitions (pubEnd life) end) -> {0 other : Transitions otherStart otherEnd} ->
  SameExternalOrchestration (fst fixtureDictionaries) tail other ->
  SameExternalOrchestration (fst fixtureDictionaries) (appendTransitions (rootFivePublicationTape life) tail) other
skipPublication {start} life tail related =
  SkipLeftInternal begin (MoreTransitions finish tail) (lifecycleInternal (fst fixtureDictionaries) begin Refl)
    (SkipLeftInternal finish tail (lifecycleInternal (fst fixtureDictionaries) finish Refl) related)
  where
    0 begin : Transition start (pubOpened life)
    begin = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (pubBegan life)

    0 finish : Transition (pubOpened life) (pubEnd life)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (pubFinished life)
