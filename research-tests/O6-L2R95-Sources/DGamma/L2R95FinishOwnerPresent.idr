module DGamma.L2R95FinishOwnerPresent

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R71FinishPlan

%default total
%unbound_implicits off

||| Both native Finish plans reach a replacement of the very owner read
||| at the source. Keep its actual target row, including its effect result.
export
0 finishOwnerPresent : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (actor : Nat) ->
  (ambient : Unit) -> (cells : Registry Nat Bool (\_ => Unit) Unit String) ->
  {0 old : Fiber Nat Bool (\_ => Unit) Unit String} -> (0 after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{ne} actor cells = Just old) -> (0 plan : FinishPlan ne ke actor ambient cells old after) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{ne} actor (registry after) = Just row)
finishOwnerPresent ne ke actor ambient cells after found
    (EmptyFinishPlan {comp} {parent} {flag} {table} {acc} view _ reached) =
  (next ** replace {p = \state => lookupFiber @{ne} actor (registry state) = Just next} (sym reached)
    (lookupReplacedFiber @{ne} actor _ next cells found))
  where
    0 next : Fiber Nat Bool (\_ => Unit) Unit String
    next = MkFiber comp parent flag table (Active acc view)
finishOwnerPresent ne ke actor ambient cells after found
    (EffectFinishPlan {comp} {parent} {flag} {table} {acc} step view _ result undo _ _ _ reached) =
  (next ** replace {p = \state => lookupFiber @{ne} actor (registry state) = Just next} (sym reached)
    (lookupReplacedFiber @{ne} actor _ next cells found))
  where
    0 next : Fiber Nat Bool (\_ => Unit) Unit String
    next = MkFiber comp parent flag (localTable result) (Active (pushLocalUndo @{ke} (componentProvisions comp) acc undo) view)
