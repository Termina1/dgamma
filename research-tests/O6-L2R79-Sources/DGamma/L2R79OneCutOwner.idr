module DGamma.L2R79OneCutOwner

import Data.DPair
import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R79OneCutResidual

%default total
%unbound_implicits off

||| Read the owner at the physical source of the original Begin.
||| The Nothing branch is excluded by that very Begin equation.
export
0 oneCutOwner :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (one : MixedPacketCut actual FZ) ->
  (owner : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
    {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    2 (registry (segmentState one)) = Just owner)
oneCutOwner actual one = observe (lookupFiber @{fst fixtureDictionaries}
  {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
  2 (registry (oldFamily actual 1))) Refl
  where
    0 observe : (seen : Maybe (Fiber Nat Bool (\_ => Unit) Unit String)) ->
      (0 read : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit}
        {world = Unit} {error = String} 2 (registry (oldFamily actual 1)) = seen) ->
      (owner : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{fst fixtureDictionaries}
        {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
        2 (registry (segmentState one)) = Just owner)
    observe (Just row) read = (row ** replace
      {p = \state => lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit}
        {world = Unit} {error = String} 2 (registry state) = Just row}
      (sym (mkDPairInjectiveFst (oneCutResidual actual one))) read)
    observe Nothing read = case trans (sym absent) raw of Refl impossible
      where
        0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin 2) (oldFamily actual 1) =
          Just (LBeginTag, oldFamily actual 2)
        raw = checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin 2) (oldFamily actual 1) (oldFamily actual 2) LBeginTag (beginEdge (passageOldPacket (reachedPassage actual)))
        0 absent : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
          {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
          (LBegin 2) (oldFamily actual 1) = Nothing
        absent = rewrite read in Refl
