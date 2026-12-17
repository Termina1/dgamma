module DGamma.L2R35OriginalNeutralPair

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R34Native
import DGamma.L2R35ObservedOpening
import DGamma.L2R35LeafSuffix
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Factor the two abstract checker results at their shared cut before
||| applying the packer to the two already admitted original Child3 edges.
export
0 originalNeutralPair : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3]
  (siblingState 14) (earlyApplicationFinal originalNeutralFinish)
originalNeutralPair = pack (siblingState 14) originalNeutralOpening originalNeutralFinish
  where
    0 pack : (start : SystemState Nat Bool (\key => Unit) Unit String) ->
      (opening : CheckedEarlyApplication Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
        (snd fixtureDictionaries) start (LBegin 3) LBeginTag) ->
      (closing : CheckedEarlyApplication Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
        (snd fixtureDictionaries) (earlyApplicationFinal opening) (LAdvance 3) LFinishTag) ->
      EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] start (earlyApplicationFinal closing)
    pack start opening closing = LeafLifeThen
      {before = start} {opened = earlyApplicationFinal opening} {finished = earlyApplicationFinal closing}
      {end = earlyApplicationFinal closing} 3 (earlyApplicationChecked opening) (earlyApplicationChecked closing)
      LeafLifeDone
