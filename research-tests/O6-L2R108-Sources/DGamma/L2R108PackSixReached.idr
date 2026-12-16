module DGamma.L2R108PackSixReached

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord

%default total
%unbound_implicits off

||| Encode the six actual evaluator results as one physically indexed tape
||| and its matching production availability, without firing any rule again.
export
packSixReached : {name, key, world, error : Type} -> {value : key -> Type} ->
  (un, iname, bn, fn, tn, mn : DecEq name) -> (uk, ik, bk, fk, tk, mk : DecEq key) ->
  (owner, child, root : name) -> (moving, selected : Component key value world error) ->
  (a, early, born, opened, finished, retired, removed : SystemState name key value world error) ->
  (0 rootRan : checkedApplyAction @{un} @{uk} (OInsert root Root moving) a = Just (OInsertTag, early)) ->
  (0 childRan : checkedApplyAction @{iname} @{ik} (OInsert child (ChildOf owner) selected) early = Just (OInsertTag, born)) ->
  (0 beginRan : checkedApplyAction @{bn} @{bk} (LBegin owner) born = Just (LBeginTag, opened)) ->
  (0 finishRan : checkedApplyAction @{fn} @{fk} (LAdvance owner) opened = Just (LFinishTag, finished)) ->
  (0 retireRan : checkedApplyAction @{tn} @{tk} (ORetire child) finished = Just (ORetireTag, retired)) ->
  (0 removeRan : checkedApplyAction @{mn} @{mk} (ORemove child) retired = Just (ORemoveTag, removed)) ->
  (out : Transitions a removed ** Subset (DGamma.CP3.AvailabilityTrace name key world error value out) (\_ =>
    nativeRequests out = (OInsert root Root moving, OInsertTag) :: oldRequestWord owner child selected))
packSixReached {name} {key} {world} {error} {value} un iname bn fn tn mn uk ik bk fk tk mk owner child root moving selected
    a early born opened finished retired removed rootRan childRan beginRan finishRan retireRan removeRan =
  step a early un uk (OInsert root Root moving) OInsertTag rootRan
    (step early born iname ik (OInsert child (ChildOf owner) selected) OInsertTag childRan
      (step born opened bn bk (LBegin owner) LBeginTag beginRan
        (step opened finished fn fk (LAdvance owner) LFinishTag finishRan
          (step finished retired tn tk (ORetire child) ORetireTag retireRan
            (step retired removed mn mk (ORemove child) ORemoveTag removeRan
              (NoTransitions ** Element (DGamma.CP3.AvailabilityEnd removed) Refl))))))
  where
    step : (c, e : SystemState name key value world error) -> (ne : DecEq name) -> (ke : DecEq key) ->
      (op : Action name key value world error) -> (tag : RuleTag) ->
      (0 ran : checkedApplyAction @{ne} @{ke} op c = Just (tag, e)) ->
      {0 word : List (Action name key value world error, RuleTag)} ->
      (suffix : Transitions e removed ** Subset (DGamma.CP3.AvailabilityTrace name key world error value suffix)
        (\_ => nativeRequests suffix = word)) ->
      (out : Transitions c removed ** Subset (DGamma.CP3.AvailabilityTrace name key world error value out)
        (\_ => nativeRequests out = (op, tag) :: word))
    step c e ne ke op tag ran (suffix ** Element tr exact) =
      (MoreTransitions (Fired ne ke op tag ran) suffix ** Element
        (DGamma.CP3.AvailabilityStep c (Fired ne ke op tag ran) suffix tr) (cong ((op, tag) ::) exact))
