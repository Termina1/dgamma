module DGamma.L2R25FourRootFixture

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireScans
import DGamma.L2R21Episode
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23ChainWord
import DGamma.L2R25FourthBirth
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import DGamma.L2R25StableCompact
import DGamma.L2R25ReleasedGroup
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Root4 at the real Child1 release; then Retire2, Root5, Retire3,
||| Root7, Root8. Both delays propagate into Root8's still-live gap.
export
0 fourRootSource :
  (trace : Transitions (triState 6) (snapshotAfter fourthCheckedBirth) **
    StableSchedule (fst triDictionaries) (snd triDictionaries) 0 (\child => Either (child = 2) (child = 3)) triBase 3 trace)
fourRootSource = (_ ** StableWait two
  (StableBirth 5 (triLeaf (Just 1)) (gRoot5 triChecks) (skip 0) (\eq => uninhabited eq)
    (\child, allowed, same => separate allowed same)
    (StableWait three (StableBirth 7 (triLeaf (Just 2)) (gRoot7 triChecks) (skip 1) (\eq => uninhabited eq)
      (\child, allowed, same => seventh allowed same)
      (StableBirth 8 (triLeaf (Just 3)) (snapshotChecked fourthCheckedBirth) (skip 2) (\eq => uninhabited eq)
        (\child, allowed, same => eighth allowed same) (StableEnd (snapshotAfter fourthCheckedBirth)))))))
  where
    0 two : StableDelay Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 0
      (\child => Either (child = 2) (child = 3)) (triState 6) (triState 7)
    two = MkStableDelay 2 (freshFiber (triLeaf Nothing) (ChildOf 0)) (Left Refl) Refl Refl Refl (gRetire2 triChecks)
    0 three : StableDelay Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries) 0
      (\child => Either (child = 2) (child = 3)) (triState 8) (triState 9)
    three = MkStableDelay 3 (freshFiber (triLeaf Nothing) (ChildOf 0)) (Right Refl) Refl Refl Refl (gRetire3 triChecks)
    0 separate : {child : Nat} -> Either (child = 2) (child = 3) -> Not (child = 5)
    separate (Left seen) same = uninhabited (trans (sym seen) same)
    separate (Right seen) same = uninhabited (trans (sym seen) same)
    0 seventh : {child : Nat} -> Either (child = 2) (child = 3) -> Not (child = 7)
    seventh (Left seen) same = uninhabited (trans (sym seen) same)
    seventh (Right seen) same = uninhabited (trans (sym seen) same)
    0 eighth : {child : Nat} -> Either (child = 2) (child = 3) -> Not (child = 8)
    eighth (Left seen) same = uninhabited (trans (sym seen) same)
    eighth (Right seen) same = uninhabited (trans (sym seen) same)
    0 skip : (k : Nat) -> (b : Nat) -> scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just (S k))) 0 b triBase = []
    skip k 0 = Refl
    skip k 1 = Refl
    skip k 2 = Refl
    skip k 3 = Refl
    skip k 4 = Refl
    skip k (S (S (S (S (S b))))) = Refl

||| Both observations read the checked original source, not a closed
||| calculation of the much larger recursively produced target.
export
0 fourRootSourceObservations : (stableDelaySum (snd fourRootSource) = 5,
  chainWord (fst fourRootSource) = [ORetire 2, OInsert 5 Root (triLeaf (Just 1)), ORetire 3,
    OInsert 7 Root (triLeaf (Just 2)), OInsert 8 Root (triLeaf (Just 3))])
fourRootSourceObservations = (Refl, Refl)
