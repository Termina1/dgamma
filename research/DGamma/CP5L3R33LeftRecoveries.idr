module DGamma.CP5L3R33LeftRecoveries

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33RecoveryWord
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native tags on the original identify no recovery actor, both globally
||| and on the actual suffix after the original child birth.
public export
0 l3r33LeftRecoveries :
  (l3r33RecoveryWord (DPair.fst (DPair.snd (l3r21RetainedReach True))) =
    [Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing, Nothing],
   l3r33RecoveryWord (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut True))))) =
    [Nothing, Nothing, Nothing, Nothing])
l3r33LeftRecoveries = (Refl, Refl)
