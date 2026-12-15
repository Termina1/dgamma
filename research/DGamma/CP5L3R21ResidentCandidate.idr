module DGamma.CP5L3R21ResidentCandidate

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R18NativeBirthPath
import DGamma.CP5L3R21BirthYield
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21RootZeroAnchor
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Build the selection candidate from the real birth and its actual
||| activation at the birth site, with an independently certified external
||| parent. This uses the scanner only before the very first generated birth.
public export
0 l3r21ResidentCandidate : (side : Bool) ->
  L3R18BirthCandidate l3r14CrossedProtocol (l3r21RetainedCursor side)
l3r21ResidentCandidate side = MkL3R18BirthCandidate (if side then 2 else 1) (if side then 5 else 3) 0 0
  [(0, 2, 0, 0, if side then 4 else 2)] (l3r7FixtureComponent 3)
  (L3R17BornGenerated (l3r21NativeBirth side))
  (L3R18PathGenerated (l3r21NativeBirth side) (activated side) (L3R18PathExternal (l3r21RootZeroAnchor side)))
  where
    0 activated : (order : Bool) -> eventParentActivation
      (registrationEventAt @{the (DecEq Nat) %search} (if order then 5 else 3)
        (l3r12RawDiscardIndex (the (DecEq Nat) %search) (if order then 5 else 3) 0 emptyRegistrationIndex
          (l3r21RetainedWord order)) (if order then 2 else 1) 0 (l3r7FixtureComponent 3)) =
      Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) (if order then 4 else 2))
    activated False = Refl
    activated True = Refl
