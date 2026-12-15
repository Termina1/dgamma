module DGamma.R269ReleasePartition

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268NativeCut
import DGamma.R269LocalHit

%default total
%unbound_implicits off

||| Distinguish the already crossed release (literal pre-pending prefix)
||| from the release still in the reconstructed native owner residue.
||| The prefix is not asserted to be an attached owner block.
public export
record R269ReleasePartition
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error} {tape : Transitions initial final}
  {at, width : Nat} {request : Action name key value world error}
  (before : R268NativeCut tape at) (afterRoot : R268NativeCut tape (S at))
  (ownerRead : R268NativeCut (cutBack afterRoot) width)
  (hit : LocatedActionOccurrence request tape) (original : Nat) where
  constructor MkR269ReleasePartition
  releasePart : Either
    (S (locatedActionOrdinal hit) = original, LT (locatedActionOrdinal hit) at,
     R269LocalHit NoTransitions (cutFront before) hit)
    (locatedActionOrdinal hit = original, LT at (locatedActionOrdinal hit),
     R269LocalHit (cutFront afterRoot) (cutFront ownerRead) hit)
