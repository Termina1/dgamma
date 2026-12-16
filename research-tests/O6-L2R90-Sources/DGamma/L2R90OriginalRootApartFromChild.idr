module DGamma.L2R90OriginalRootApartFromChild

import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R89OriginalCutProximity
import DGamma.L2R90OriginalChildBirth

%default total
%unbound_implicits off

||| Genuine original two-ordinal uniqueness rules out moving name 5 over
||| Child5's original insertion. This strong input is not a screen field.
export
0 originalRootApartFromChild :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) run) -> Not (root = 5)
originalRootApartFromChild {comp} {ordinal} birth cut old unique Refl =
  case originalChildBirth birth cut old of
    Element child atCut => distinct ordinal (trans (sym atCut)
      (trans (uniqueInsertionPosition unique 5 (ChildOf 2) Root (smallComponent False) comp child birth)
        (sym (originalCutProximity birth cut old))))
  where
    0 distinct : (n : Nat) -> Not (n = n + 5)
    distinct Z Refl impossible
    distinct (S n) same = distinct n (injective same)
