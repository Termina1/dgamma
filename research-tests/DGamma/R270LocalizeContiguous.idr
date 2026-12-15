module DGamma.R270LocalizeContiguous

import Data.List
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R268RibbonWord
import DGamma.R269LocalHit
import DGamma.R269ReadLocalHit
import DGamma.R270LocalRibbon

%default total
%unbound_implicits off

||| Localize every measured edge, using the adjacent slots rather than
||| matching labels or scanning for another birth or control.
public export
0 r270LocalizeContiguous : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial start) -> (segment : Transitions start end) -> (outside : Transitions end final) ->
  (0 split : appendTransitions front (appendTransitions segment outside) = tape) ->
  {at : Nat} -> {points : List Nat} -> {ribbon : R268ImageRibbon tape (at :: points)} ->
  R268ContiguousRibbon ribbon -> LTE (transitionCount front) at ->
  LTE (at + length (r268RibbonWord ribbon)) (transitionCount front + transitionCount segment) ->
  R270LocalRibbon front segment ribbon
r270LocalizeContiguous front segment outside split (R268ContiguousLast {left} site) lower upper =
  (r269ReadLocalHit front segment outside split (actualOccurrence site)
    (replace {p = LTE (transitionCount front)} (sym (actualOrdinal site)) lower)
    (replace {p = \slot => LT slot (transitionCount front + transitionCount segment)} (sym (actualOrdinal site))
      (replace {p = \slot => LTE slot (transitionCount front + transitionCount segment)}
        (trans (sym (plusSuccRightSucc left Z)) (cong S (plusZeroRightNeutral left))) upper)), ())
r270LocalizeContiguous front segment outside split (R268ContiguousNext {left} {tail} site next later) lower upper =
  (r269ReadLocalHit front segment outside split (actualOccurrence site)
    (replace {p = LTE (transitionCount front)} (sym (actualOrdinal site)) lower)
    (replace {p = \slot => LT slot (transitionCount front + transitionCount segment)} (sym (actualOrdinal site))
      (transitive (LTESucc (lteAddRight left))
        (replace {p = \slot => LTE slot (transitionCount front + transitionCount segment)}
          (sym (plusSuccRightSucc left (length (r268RibbonWord tail)))) upper))),
   r270LocalizeContiguous front segment outside split later
     (replace {p = LTE (transitionCount front)} next (lteSuccRight lower))
     (replace {p = \slot => LTE slot (transitionCount front + transitionCount segment)}
       (trans (sym (plusSuccRightSucc left (length (r268RibbonWord tail)))) (cong (+ length (r268RibbonWord tail)) next)) upper))
