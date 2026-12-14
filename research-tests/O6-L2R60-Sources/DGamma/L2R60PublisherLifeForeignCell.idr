module DGamma.L2R60PublisherLifeForeignCell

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

||| The two checked native publisher edges leave every distinct actor's
||| entire row unchanged. In particular a not-yet-started publisher stays fresh.
export
0 publisherLifeForeignCell : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {owner : Nat} -> {key : Bool} -> (selected : Nat) -> (0 foreign : Not (selected = owner)) ->
  (life : PublishedRootLife owner key start) ->
  lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} selected (registry (pubEnd life)) =
    lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} selected (registry start)
publisherLifeForeignCell {start} {owner} selected foreign life = trans
  (frame (LAdvance owner) LFinishTag (pubOpened life) (pubEnd life) (pubFinished life) foreign)
  (frame (LBegin owner) LBeginTag start (pubOpened life) (pubBegan life) foreign)
  where
    0 frame : (act : Action Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) ->
      (before, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
      (0 fired : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} act before = Just (tag, after)) ->
      (0 other : Not (selected = actionOwner act)) ->
      lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} selected (registry after) = lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String} @{fst fixtureDictionaries} selected (registry before)
    frame act tag before after fired other = systemLocalUpdateForeign (fst fixtureDictionaries) selected (actionOwner act)
      other before after (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries) act before after tag
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) act before after tag fired))
