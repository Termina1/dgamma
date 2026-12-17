module DGamma.R260SameMeasuredLabels

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19WholeRootObstructionSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead

%default total
%unbound_implicits off

||| Same tape and same ordinal identify both the request and its native tag,
||| without any inference from equality of action values to physical identity.
public export
0 r260SameMeasuredLabels : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> {at : Nat} ->
  {left, right : Action name key value world error} -> {lt, rt : RuleTag} ->
  (a : R239MeasuredSite left lt at trace) -> (b : R239MeasuredSite right rt at trace) ->
  (left = right, lt = rt)
r260SameMeasuredLabels trace a b =
  (o19SameOrdinalAction trace (actualOccurrence a) (actualOccurrence b) coordinate,
   trans (sym (actualRule a))
     (trans (r240SameOrdinalTag trace (actualOccurrence a) (actualOccurrence b) coordinate) (actualRule b)))
  where
    0 coordinate : locatedActionOrdinal (actualOccurrence a) = locatedActionOrdinal (actualOccurrence b)
    coordinate = trans (actualOrdinal a) (sym (actualOrdinal b))
