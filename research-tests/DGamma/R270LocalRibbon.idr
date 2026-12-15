module DGamma.R270LocalRibbon

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R268ImageRibbon
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| Native occurrences of the measured images inside one fixed segment.
||| Every field is tied to its exact global hit, even for repeated tags.
public export
0 R270LocalRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, start, end, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  (front : Transitions initial start) -> (segment : Transitions start end) ->
  {points : List Nat} -> R268ImageRibbon tape points -> Type
R270LocalRibbon front segment R268ImagesEnd = Unit
R270LocalRibbon front segment (R268ImageThen site tail) =
  (R269LocalHit front segment (actualOccurrence site), R270LocalRibbon front segment tail)
