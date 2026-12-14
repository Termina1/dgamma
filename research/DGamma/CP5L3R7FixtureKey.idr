module DGamma.CP5L3R7FixtureKey

import Decidable.Equality

%default total
%unbound_implicits off

||| The distinguishing diagnostic uses no coeffect keys. The explicit empty
||| dictionary lets us prove independence for arbitrary effect-state origins,
||| not only for a few snapshots in the diagnostic tapes.
||| No equality decision can be invoked with a runtime inhabitant.

public export
DecEq Void where
  decEq key impossible
