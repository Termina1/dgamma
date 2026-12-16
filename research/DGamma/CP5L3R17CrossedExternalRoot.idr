module DGamma.CP5L3R17CrossedExternalRoot

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12CrossedExternalWord
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17LocateCursorHead
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root 0@0 on each original is the actual first external input, as
||| certified by the R12 native projection (not a generation-map equation).
public export
0 l3r17CrossedExternalRoot : (side : Bool) ->
  L3R17ExternalBirth (l3r15FixtureCursor side) 0 0 0 (l3r7FixtureComponent 0)
l3r17CrossedExternalRoot side = case l3r17LocateCursorHead (l3r15FixtureCursor side)
  (L3R17PrefixStart (l3r15FixtureCursor side)) of
    (birth ** (ordinal, _)) => MkL3R17ExternalBirth birth ordinal
      [(0, OInsert 0 Root (l3r7FixtureComponent 0)), (16, ORetire 0)]
      (l3r12CrossedExternalWord side) Here Refl
