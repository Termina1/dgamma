module DGamma.L2R62ReadPublisherStageAtFinish

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOpenedPayload
import DGamma.L2R60PublisherStageRead

%default total
%unbound_implicits off

||| Build an iterator descriptor at the actual checked Finish edge.
||| No effect-map equality is asserted from a comparison of endpoints.
export
0 readPublisherStageAtFinish : (actor : Nat) -> (key : Bool) ->
  {0 initial, final : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tape : Transitions initial final} ->
  (0 before, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance actor) before = Just (LFinishTag, after)) ->
  (0 at : OccursIn (Fired {before} {afterState = after} (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance actor) LFinishTag checked) tape) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} actor (registry before) = Just (publisherOpenedCell key)) ->
  PublisherStageRead tape actor key
readPublisherStageAtFinish actor key before after checked at found = MkPublisherStageRead
  (StageFromAdvance {before} {afterState = after} (fst fixtureDictionaries) (snd fixtureDictionaries) actor LFinishTag checked at
    (publisherOpenedCell key) found [publishingStep key] id EmptyView Refl (publishingStep key) [] SuffixHere)
  (\_ => Refl)
