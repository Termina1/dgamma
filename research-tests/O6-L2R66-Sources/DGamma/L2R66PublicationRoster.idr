module DGamma.L2R66PublicationRoster

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4ProgressProgramBound
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66CheckedLiveRoster

%default total
%unbound_implicits off

||| Publication changes installed values and lifecycle, not declarations.
||| The intermediate lookup is recovered from the real Finish source.
export
0 publicationRoster : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) ->
  declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry (pubEnd life))) =
  declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry start))
publicationRoster {start} life =
  case lifecycleActorPresent (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5)
    start (pubOpened life) LBeginTag rawBegin Refl of
      (fresh ** foundFresh) =>
        case lifecycleActorPresent (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5)
          (pubOpened life) (pubEnd life) LFinishTag rawFinish Refl of
            (opened ** foundOpen) =>
              trans (checkedLiveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag
                (pubOpened life) (pubEnd life) (pubFinished life) opened (pubCell life) foundOpen (pubFound life))
                (checkedLiveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag
                  start (pubOpened life) (pubBegan life) fresh opened foundFresh foundOpen)
  where
    0 rawBegin : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 5) start = Just (LBeginTag, pubOpened life)
    rawBegin = checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 5) start (pubOpened life) LBeginTag (pubBegan life)

    0 rawFinish : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance 5) (pubOpened life) = Just (LFinishTag, pubEnd life)
    rawFinish = checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag (pubFinished life)
