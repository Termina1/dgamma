module DGamma.L2R74QuietExtension

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts

%default total
%unbound_implicits off

||| One native post-prefix region. Its split is an equality to the actual
||| whole tape (not merely an action word), and every payload sees quiet.
public export
record QuietExtension {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key)
  {initial, pivot, final : SystemState name key value world error}
  (past : Transitions initial pivot) (whole : Transitions initial final) where
  constructor MkQuietExtension
  quietTail : Transitions pivot final
  quietTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value quietTail
  0 quietSplit : appendTransitions past quietTail = whole
  0 quietForSeed : (seed : Component key value world error) -> ReleaseQuietCuts ne ke seed past quietTail
