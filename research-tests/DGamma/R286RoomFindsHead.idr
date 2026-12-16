module DGamma.R286RoomFindsHead

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R284PhysicalSuccessor

%default total
%unbound_implicits off

||| Positive physical head room rules out the actual successor observer's
||| end test. The returned hit is its real head, not a chosen image.
public export
0 r286RoomFindsHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {tape : Transitions first final} ->
  {action : Action name key value world error} -> (left : LocatedActionOccurrence action tape) ->
  LT (S (locatedActionOrdinal left)) (transitionCount tape) ->
  (request : Action name key value world error ** next : LocatedActionOccurrence request tape **
    locatedActionOrdinal next = S (locatedActionOrdinal left))
r286RoomFindsHead left room = case r284PhysicalSuccessor left of
  Left atEnd => void (succNotLTEpred (replace {p = LTE (S (S (locatedActionOrdinal left)))} (sym atEnd) room))
  Right actual => actual
