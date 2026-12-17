module DGamma.CP5L3R22UnitVoidAccumulators

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Fixture-specific extensional accumulator relation: each output has Unit
||| ambient and an empty binding list since no Void key can be stored. This
||| does not identify functions, accumulated inverses, or erased certificates.
public export
0 l3r22UnitVoidAccumulators :
  {provision : CoeffectSpec Void} ->
  (left, right : LocalState Void (const Unit) Unit provision -> LocalState Void (const Unit) Unit provision) ->
  AccumulatorRelated left right
l3r22UnitVoidAccumulators {provision} left right input =
  MkLocalStateRuntimeRelated (unit (localWorld (left input)) (localWorld (right input)))
    (trans (empty (ownedValues (localTable (left input)))) (sym (empty (ownedValues (localTable (right input))))))
  where
    0 unit : (a, b : Unit) -> a = b
    unit () () = Refl
    0 empty : (table : CoeffectContext Void (const Unit)) -> bindings table = []
    empty (MkCoeffectContext [] _) = Refl
    empty (MkCoeffectContext (Bind impossibleKey _ :: _) _) = absurd impossibleKey
