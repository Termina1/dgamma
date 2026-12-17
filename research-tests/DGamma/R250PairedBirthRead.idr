module DGamma.R250PairedBirthRead

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250BirthTails
import DGamma.R250LifecycleRead
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Physical read classification on both authentic tapes. Roots are in the
||| first three slots, and any generated birth is exactly child3 of parent0
||| at slot 4 with its actual catalogued component.
public export
0 r250PairedBirthRead : (side : Bool) -> (ordinal, actor : Nat) -> (parent : Parent Nat) ->
  (component : Component R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape side) = Just (OInsert actor parent component) ->
  (case parent of
    Root => LT ordinal 3
    ChildOf owner => (ordinal = 4, actor = 3, owner = 0, component = r45Child))
r250PairedBirthRead side Z actor Root component read = LTESucc LTEZero
r250PairedBirthRead side Z actor (ChildOf owner) component read = case read of Refl impossible
r250PairedBirthRead side (S Z) actor Root component read = LTESucc (LTESucc LTEZero)
r250PairedBirthRead side (S Z) actor (ChildOf owner) component read = case read of Refl impossible
r250PairedBirthRead side (S (S Z)) actor Root component read = LTESucc (LTESucc (LTESucc LTEZero))
r250PairedBirthRead side (S (S Z)) actor (ChildOf owner) component read = case read of Refl impossible
r250PairedBirthRead side (S (S (S Z))) actor Root component read = case read of Refl impossible
r250PairedBirthRead side (S (S (S Z))) actor (ChildOf owner) component read = case read of Refl impossible
r250PairedBirthRead side (S (S (S (S Z)))) actor Root component read = case read of Refl impossible
r250PairedBirthRead side (S (S (S (S Z)))) actor (ChildOf owner) component read = case justInjective read of Refl => (Refl, Refl, Refl, Refl)
r250PairedBirthRead side (S (S (S (S (S later))))) actor parent component read =
  case r250LifecycleRead (fst (r250BirthTails side)) later (OInsert actor parent component) read of Refl impossible
