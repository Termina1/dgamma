module DGamma.R251SerialGap

import DGamma.Calculus

%default total
%unbound_implicits off

||| A dependent gap between two actual initial segments, with its exact
||| splice equation. Neither its endpoints nor its edges are just counts.
public export
record R251SerialGap
  (name, key, world, error : Type) (value : key -> Type)
  {initial, first, second : SystemState name key value world error}
  (prior : Transitions initial first) (later : Transitions initial second) where
  constructor R251Gap
  serialGapTrace : Transitions first second
  0 serialGapExact : appendTransitions prior serialGapTrace = later
