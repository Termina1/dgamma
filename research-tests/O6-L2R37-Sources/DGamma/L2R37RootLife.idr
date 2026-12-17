module DGamma.L2R37RootLife

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19ResolvedOpeningRowSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R35EmptyLeafRules
import DGamma.L2R35LeafSuffix
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Both successful rule applications retain their own checked states;
||| the only inputs are occupancy and the monitor at the actual cut.
export
0 openAndFinishRoot : (actor : Nat) -> (provision : Bool) ->
  (start : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 occupied : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \k => Unit} @{fst fixtureDictionaries} actor (registry start) =
      Just (freshFiber (anchorComponent provision) Root)) ->
  (0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} start = True) ->
  (end : SystemState Nat Bool (\key => Unit) Unit String **
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start end)
openAndFinishRoot actor provision start occupied valid =
  pack (o19BeginAtResolvedState (fst fixtureDictionaries) (snd fixtureDictionaries) actor start
    (anchorComponent provision) Root (fiberTable (freshFiber {name = Nat} (anchorComponent provision) Root))
    EmptyView occupied Refl valid)
  where
    0 pack : (opening : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin actor) LBeginTag) ->
      (end : SystemState Nat Bool (\key => Unit) Unit String **
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start end)
    pack opening = close opening
      (finishEmptyLeafFromOpening (fst fixtureDictionaries) (snd fixtureDictionaries)
        actor Root (componentProvisions (anchorComponent provision)) start occupied opening)
      where
        0 close : (opened : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
          (fst fixtureDictionaries) (snd fixtureDictionaries) start (LBegin actor) LBeginTag) ->
          (finished : CheckedEarlyApplication Nat Bool Unit String (\key => Unit)
            (fst fixtureDictionaries) (snd fixtureDictionaries) (earlyApplicationFinal opened) (LAdvance actor) LFinishTag) ->
          (end : SystemState Nat Bool (\key => Unit) Unit String **
            EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start end)
        close opened finished = (earlyApplicationFinal finished **
          LeafLifeThen {before = start} {opened = earlyApplicationFinal opened}
            {finished = earlyApplicationFinal finished} {end = earlyApplicationFinal finished} actor
            (earlyApplicationChecked opened) (earlyApplicationChecked finished) LeafLifeDone)
