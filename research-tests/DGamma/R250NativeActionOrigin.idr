module DGamma.R250NativeActionOrigin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.R250PairedRuleSite
import DGamma.R250RuleReadAt
import DGamma.R250LocatedRuleAt
import DGamma.R250LocateRuleAt

%default total
%unbound_implicits off

||| On the real paired tapes each right action has a physical left origin
||| with the same tag. Authentic common-prefix occurrences keep their slot.
public export
0 r250NativeActionOrigin : {action : Action Nat R45Key R45Value Unit String} ->
  (right : LocatedActionOccurrence action (r250PairedTape True)) ->
  (left : LocatedActionOccurrence action (r250PairedTape False) **
    (transitionTag (locatedTransition left) = transitionTag (locatedTransition right),
     LT (locatedActionOrdinal right) 8 -> locatedActionOrdinal left = locatedActionOrdinal right))
r250NativeActionOrigin {action} right = case r250PairedRuleSite (locatedActionOrdinal right) of
  (sourcePosition ** (sameRule, fixedPrefix)) =>
    case r250LocateRuleAt (r250PairedTape False) sourcePosition action (transitionTag (locatedTransition right))
      (trans (sym sameRule) (r250LocatedRuleAt (r250PairedTape True) right)) of
        (left ** (leftAt, leftTagged)) => (left ** (leftTagged, \within => trans leftAt (fixedPrefix within)))
