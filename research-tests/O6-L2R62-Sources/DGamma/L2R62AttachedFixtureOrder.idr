module DGamma.L2R62AttachedFixtureOrder

import Data.Nat

%default total
%unbound_implicits off

||| Explicit local scheduler priority for this fixture: Parent0, then
||| Root5, then Child3, then Root4. This is a chosen lifecycle order,
||| not a claim that the paper forces these tie-breaks or that all
||| attached episodes elsewhere admit this order.
public export
attachedFixtureInversion : Nat -> Nat -> Bool
attachedFixtureInversion earlier later = lt (rank later) (rank earlier)
  where
    rank : Nat -> Nat
    rank 0 = 0
    rank 5 = 1
    rank 3 = 2
    rank 4 = 3
    rank _ = 4
