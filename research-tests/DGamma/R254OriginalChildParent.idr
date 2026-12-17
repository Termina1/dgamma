module DGamma.R254OriginalChildParent

import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251RootLeading
import DGamma.R251SerialEpisode
import DGamma.R252ThirdRootGap
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes
import DGamma.R252TripleTails
import DGamma.R252TripleTape
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Observe the child and licensor from the actual R252 source slot.
||| No other physical index can read a child-parent insertion.
public export
0 r254OriginalChildParent :
  (position, child, parent : Nat) -> (component : Component R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value position r252TripleTape =
    Just (OInsert child (ChildOf parent) component) ->
  (position = 4, child = 3, parent = 0, component = r45Child)
r254OriginalChildParent Z child parent component read = case read of Refl impossible
r254OriginalChildParent (S Z) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S Z)) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S Z))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S Z)))) child parent component read = case justInjective read of Refl => (Refl, Refl, Refl, Refl)
r254OriginalChildParent (S (S (S (S (S Z))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S Z)))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S Z))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S Z)))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S Z))))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S (S Z)))))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) child parent component read = case read of Refl impossible
r254OriginalChildParent (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S later))))))))))))))) child parent component read = case read of Refl impossible
