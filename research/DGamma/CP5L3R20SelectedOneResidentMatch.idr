module DGamma.CP5L3R20SelectedOneResidentMatch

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
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R20SelectedOneAlignment
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Attach the selector-certified 1 -> 1 alignment to both actual native
||| end-stamp and uninterrupted-residence witnesses. Neither direction
||| reads the R12 historical raw image as a match.
public export
0 l3r20SelectedOneResidentMatch : (sideL, sideR : Bool) ->
  L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR)
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
     (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)]
    [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 2),
     (2, MkRegistrationGeneration 2 4), (3, MkRegistrationGeneration 3 8)] 1 1 2
l3r20SelectedOneResidentMatch sideL sideR = case l3r17ChildOneStampedSuffix sideL of
  (lastL ** scanL) => case l3r17ChildOneStampedSuffix sideR of
    (lastR ** scanR) => MkL3R18MatchedResidentBirth 2 0 0 0 0 0 0 0 0
      (l3r7FixtureComponent 1) (l3r7FixtureComponent 1)
      (MkL3R18ResidentBirth (l3r17ChildOneBirth sideL) lastL scanL Refl (l3r17CrossedChildOneLiveTail sideL))
      (MkL3R18ResidentBirth (l3r17ChildOneBirth sideR) lastR scanR Refl (l3r17CrossedChildOneLiveTail sideR))
      (l3r20SelectedOneAlignment sideL sideR)
