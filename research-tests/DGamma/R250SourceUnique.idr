module DGamma.R250SourceUnique

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import Data.Maybe

%default total
%unbound_implicits off

||| All four authentic births are globally unique by their physical reads.
public export
0 r250SourceUnique : UniqueRawNameInsertions Nat R45Key Unit String R45Value
  r45NameEq r45KeyEq r250SourceTrace
r250SourceUnique = MkUniqueRawNameInsertions
  (\actor, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (locate actor (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat R45Key Unit String R45Value r250SourceTrace actor leftParent leftComponent left))
      (sym (locate actor (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat R45Key Unit String R45Value r250SourceTrace actor rightParent rightComponent right))))
  where
    birthCut : Nat -> Nat
    birthCut Z = 0
    birthCut (S Z) = 1
    birthCut (S (S Z)) = 2
    birthCut (S (S (S Z))) = 4
    birthCut (S (S (S (S farther)))) = 0

    0 locate : (actor, ordinal : Nat) ->
      rawInsertionNameAt Nat R45Key Unit String R45Value ordinal r250SourceTrace = Just actor ->
      ordinal = birthCut actor
    locate actor Z read = cong birthCut (justInjective read)
    locate actor (S Z) read = cong birthCut (justInjective read)
    locate actor (S (S Z)) read = cong birthCut (justInjective read)
    locate actor (S (S (S Z))) read = case read of Refl impossible
    locate actor (S (S (S (S Z)))) read = cong birthCut (justInjective read)
    locate actor (S (S (S (S (S Z))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S Z)))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S (S Z))))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S (S (S Z)))))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S (S (S (S Z))))))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S (S (S (S (S Z)))))))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) read = case read of Refl impossible
    locate actor (S (S (S (S (S (S (S (S (S (S (S (S farther)))))))))))) read = case read of Refl impossible
