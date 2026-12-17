module DGamma.L2R90CutRestoration

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R12PacketContiguity
import DGamma.L2R72PhysicalCut
import DGamma.L2R72RestoredPassage

%default total
%unbound_implicits off

||| Success at an exact physical cut. Its coordinate is fixed at assembly
||| introduction, not compared against the projection of a legacy result.
public export
record CutRestoration {first, oldEnd, before : SystemState Nat Bool (\_ => Unit) Unit String}
  (run : Transitions first oldEnd) (root : Nat) (comp : Component Bool (\_ => Unit) Unit String)
  {beforeTape : Transitions first before} {ordinal : Nat} (cut : PhysicalCut beforeTape ordinal)
  (newEnd : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkCutRestoration
  cutActual : RestoredPassage run root comp newEnd
  0 cutPrefixCount : transitionCount (passagePrefix (reachedPassage cutActual)) = ordinal
