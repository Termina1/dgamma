module DGamma.L2R85FourCutFresh

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemove
import DGamma.L2R85OriginalFourFresh

%default total
%unbound_implicits off

||| Freshness at the physical cut used by the replay, without a mixed read.
export
0 fourCutFresh :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) ->
  (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit}
    {world = Unit} {error = String} (passageRoot (reachedPassage actual)) (registry (segmentState cut)) = Nothing
fourCutFresh actual cut = replace
  {p = \state => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit}
    {error = String} (passageRoot (reachedPassage actual)) (registry state) = Nothing}
  (sym (mkDPairInjectiveFst (fourCutRemove actual cut)))
  (originalFourFresh (oldFamily actual) (newFamily actual) (reachedPassage actual))
