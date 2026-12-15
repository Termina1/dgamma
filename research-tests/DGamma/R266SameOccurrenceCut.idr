module DGamma.R266SameOccurrenceCut

import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape

%default total
%unbound_implicits off

||| On one literal trace, equal absolute positions read the same native
||| pre-state. Equality of repeated raw request labels is not used.
public export
0 r266SameOccurrenceCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  {left, right : Action name key value world error} ->
  (old : LocatedActionOccurrence left tape) -> (new : LocatedActionOccurrence right tape) ->
  locatedActionOrdinal old = locatedActionOrdinal new -> actionBeforeState old = actionBeforeState new
r266SameOccurrenceCut {tape} old new same = cong DPair.fst
  (r236SameNativePrefix tape
    (beforeActionOccurrence old) (MoreTransitions (locatedTransition old) (afterActionOccurrence old)) (actionOccurrenceDecomposition old)
    (beforeActionOccurrence new) (MoreTransitions (locatedTransition new) (afterActionOccurrence new)) (actionOccurrenceDecomposition new) same)
