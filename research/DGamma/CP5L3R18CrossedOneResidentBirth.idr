module DGamma.CP5L3R18CrossedOneResidentBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15ChildOneCursor
import DGamma.CP5L3R15CrossedTail
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17ChildOneStampedSuffix
import DGamma.CP5L3R17CrossedChildOneLiveTail
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18ResidentBirth
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Join the genuine suffix scan and the presence frame without moving to
||| another tape. The initial generation at cut 3 reduces from this exact
||| native birth packet and its scanned prefix.
public export
0 l3r18CrossedOneResidentBirth : (side : Bool) ->
  L3R18ResidentBirth l3r14CrossedProtocol (l3r15FixtureCursor side)
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
     (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]
    1 2 0 0 0 0 (l3r7FixtureComponent 1)
l3r18CrossedOneResidentBirth side = case l3r17ChildOneStampedSuffix side of
  (last ** scanned) => MkL3R18ResidentBirth (l3r17ChildOneBirth side) last scanned Refl
    (l3r17CrossedChildOneLiveTail side)
