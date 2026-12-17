module DGamma.R247ContinuationInterval

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R246ContinuationLocation
import DGamma.R246ContinuationWidth
import DGamma.R246ReachedContinuation
import DGamma.R247ContinuationEnd
import Data.Nat

%default total
%unbound_implicits off

||| All native selected coordinates of the continued tail lie in its
||| genuinely measured reached interval. No oral assumption of an end
||| boundary or equality of dependent suffix cells is used.
public export
0 r247ContinuationInterval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final, oldStart, oldEnd : SystemState name key value world error} ->
  {reached : Transitions initial final} -> {start : Nat} ->
  (old : Transitions oldStart oldEnd) ->
  (continuation : R246ReachedContinuation name key world error value reached start (macroNativeWord old)) ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action (continuationTape continuation)) ->
  (hit : LocatedActionOccurrence action reached **
    (locatedActionOrdinal hit = start + locatedActionOrdinal local,
     LTE start (locatedActionOrdinal hit), LT (locatedActionOrdinal hit) (transitionCount reached),
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition local)))
r247ContinuationInterval {reached} {start} old continuation local =
  case r246ContinuationLocation continuation local of
    (hit ** (coordinate, tag)) => (hit ** (coordinate,
      replace {p = LTE start} (sym coordinate) (lteAddRight start),
      replace {p = \both => LT (fst both) (snd both)} (sym (cong2 MkPair coordinate (r247ContinuationEnd old continuation)))
        (liftStart start (replace {p = LT (locatedActionOrdinal local)} (r246ContinuationWidth old continuation) (o19LocatedOrdinalBound local))), tag))
  where
    0 liftStart : (offset : Nat) -> {left, right : Nat} -> LT left right -> LT (offset + left) (offset + right)
    liftStart Z bound = bound
    liftStart (S k) bound = LTESucc (liftStart k bound)
