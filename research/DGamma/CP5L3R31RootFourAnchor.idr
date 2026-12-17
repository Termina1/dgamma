module DGamma.CP5L3R31RootFourAnchor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R21ExternalWord
import DGamma.CP5L3R21LocateWordSite
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The other exact external anchor: the real independent Root4 birth
||| is at physical coordinate 1 and external input slot 1 on each tape.
public export
0 l3r31RootFourAnchor : (side : Bool) ->
  L3R17ExternalBirth (l3r21RetainedCursor side) 4 1 1 (l3r7FixtureComponent 2)
l3r31RootFourAnchor side = read (l3r21RetainedCursor side) (l3r21ExternalWord side)
  where
    rows : List (Nat, Action Nat Void (const Unit) Unit Void)
    rows = [(0, OInsert 0 Root (l3r7FixtureComponent 1)), (1, OInsert 4 Root (l3r7FixtureComponent 2))]

    0 read : {rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {end : SystemState Nat Void (const Unit) Unit Void} ->
      (origin : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (OInsert 0 Root (l3r7FixtureComponent 1) :: OInsert 4 Root (l3r7FixtureComponent 2) :: rest) end) ->
      (0 ext : L3R12ExternalInputWord (the (DecEq Nat) %search) 0 (cutTape origin) rows) ->
      L3R17ExternalBirth origin 4 1 1 (l3r7FixtureComponent 2)
    read origin ext =
      case l3r21LocateWordSite {site = 1} (cutWord origin) (L3R10WordTail L3R10WordHead) of
        (occ ** exact) => MkL3R17ExternalBirth occ exact rows ext (There Here) Refl
