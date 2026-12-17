module DGamma.R250PairedUnique

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250PairedTape
import Data.List
import Decidable.Equality
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250BirthTails
import DGamma.R250LifecycleRead
import Data.Fin
import Data.Maybe

%default total
%unbound_implicits off

||| Each actual native tape has one physical insertion per raw name.
||| The origin coordinate is derived from the native read, not from a map.
public export
0 r250PairedUnique : (side : Bool) -> UniqueRawNameInsertions Nat R45Key Unit String R45Value
  r45NameEq r45KeyEq (r250PairedTape side)
r250PairedUnique side = MkUniqueRawNameInsertions
  (\actor, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (birthPosition (locatedActionOrdinal left) actor leftParent leftComponent
      (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side)
        (OInsert actor leftParent leftComponent) left))
      (sym (birthPosition (locatedActionOrdinal right) actor rightParent rightComponent
        (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side)
          (OInsert actor rightParent rightComponent) right))))
  where
    birthCut : Nat -> Nat
    birthCut Z = 0
    birthCut (S Z) = 1
    birthCut (S (S Z)) = 2
    birthCut (S (S (S Z))) = 4
    birthCut (S (S (S (S farther)))) = 0

    insertName : Action Nat R45Key R45Value Unit String -> Maybe Nat
    insertName (OInsert actor parent component) = Just actor
    insertName _ = Nothing

    0 birthPosition : (ordinal, actor : Nat) -> (parent : Parent Nat) ->
      (component : Component R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape side) = Just (OInsert actor parent component) ->
      ordinal = birthCut actor
    birthPosition Z actor parent component read = cong birthCut (justInjective (cong insertName (justInjective read)))
    birthPosition (S Z) actor parent component read = cong birthCut (justInjective (cong insertName (justInjective read)))
    birthPosition (S (S Z)) actor parent component read = cong birthCut (justInjective (cong insertName (justInjective read)))
    birthPosition (S (S (S Z))) actor parent component read = case read of Refl impossible
    birthPosition (S (S (S (S Z)))) actor parent component read = cong birthCut (justInjective (cong insertName (justInjective read)))
    birthPosition (S (S (S (S (S later))))) actor parent component read =
      case r250LifecycleRead (fst (r250BirthTails side)) later (OInsert actor parent component) read of Refl impossible
