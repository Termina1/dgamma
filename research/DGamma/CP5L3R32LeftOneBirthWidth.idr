module DGamma.CP5L3R32LeftOneBirthWidth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R32BirthWidthFromWord
import DGamma.CP5L3R32LocatedGeneratedBirth
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual original left 1@2 was born with a two-step program.
public export
0 l3r32LeftOneBirthWidth :
  (birth : L3R32LocatedGeneratedBirth Nat Void Unit Void (const Unit)
    (DPair.fst (DPair.snd (l3r7FixtureReach False))) 1 (MkRegistrationGeneration 1 2)) ->
  length (componentProgram (birthComponent birth)) = 2
l3r32LeftOneBirthWidth birth = l3r32BirthWidthFromWord
  (DPair.snd (DPair.snd (l3r7FixtureReach False))) birth 1 (ChildOf 0)
  (l3r7FixtureComponent 1) (L3R10WordTail (L3R10WordTail L3R10WordHead))
