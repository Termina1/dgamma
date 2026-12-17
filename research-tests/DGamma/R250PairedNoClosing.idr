module DGamma.R250PairedNoClosing

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5RawClosingRankSpike
import DGamma.R249NoClosingWithoutUnload

%default total
%unbound_implicits off

||| Neither authentic tape has an Unload, hence neither contains a
||| closing episode. This is separate from the empty A9 control domains.
public export
0 r250PairedNoClosing : (side : Bool) ->
  NoClosingEpisodes Nat R45Key Unit String R45Value r45NameEq r45KeyEq (r250PairedTape side)
r250PairedNoClosing side = r249NoClosingWithoutUnload (\actor, hit => reject side (locatedActionOrdinal hit) actor
  (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side) (LUnload actor) hit))
  where
    0 moved : (rightFirst : Bool) -> (ordinal, actor : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250MovedSuffix rightFirst) = Just (LUnload actor) -> Void
    moved False Z actor read = case read of Refl impossible
    moved False (S Z) actor read = case read of Refl impossible
    moved False (S (S Z)) actor read = case read of Refl impossible
    moved False (S (S (S Z))) actor read = case read of Refl impossible
    moved False (S (S (S (S farther)))) actor read = case read of Refl impossible
    moved True Z actor read = case read of Refl impossible
    moved True (S Z) actor read = case read of Refl impossible
    moved True (S (S Z)) actor read = case read of Refl impossible
    moved True (S (S (S Z))) actor read = case read of Refl impossible
    moved True (S (S (S (S farther)))) actor read = case read of Refl impossible

    0 reject : (rightFirst : Bool) -> (ordinal, actor : Nat) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape rightFirst) = Just (LUnload actor) -> Void
    reject rightFirst Z actor read = case read of Refl impossible
    reject rightFirst (S Z) actor read = case read of Refl impossible
    reject rightFirst (S (S Z)) actor read = case read of Refl impossible
    reject rightFirst (S (S (S Z))) actor read = case read of Refl impossible
    reject rightFirst (S (S (S (S Z)))) actor read = case read of Refl impossible
    reject rightFirst (S (S (S (S (S Z))))) actor read = case read of Refl impossible
    reject rightFirst (S (S (S (S (S (S Z)))))) actor read = case read of Refl impossible
    reject rightFirst (S (S (S (S (S (S (S Z))))))) actor read = case read of Refl impossible
    reject rightFirst (S (S (S (S (S (S (S (S farther)))))))) actor read = moved rightFirst farther actor read
