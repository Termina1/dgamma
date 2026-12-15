module DGamma.CP5L3R31ForwardResident

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R21AlignedResidentBirths
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21LiveTailObserved
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21StampedSuffix
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Match the actual resident 1@3 to 2@5, retaining both native suffix scans.
public export
0 l3r31ForwardResident :
  L3R18MatchedResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor False) (l3r21RetainedCursor True)
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False))
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) 1 2 3
l3r31ForwardResident = case resident False of
  (left ** exactL) => case resident True of
    (right ** exactR) => MkL3R18MatchedResidentBirth 5 0 0 0 0 0 0 2 2
      (l3r7FixtureComponent 3) (l3r7FixtureComponent 3) left right
      (aligned exactL exactR)
  where
    0 present : {answer : Type} -> (observed : Maybe answer) -> (0 readback : isJust observed = True) -> answer
    present (Just witness) _ = witness
    present Nothing Refl impossible

    0 resident : (side : Bool) ->
      (packet : L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor side)
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
        (if side then 2 else 1) (if side then 5 else 3) 0 0 0 2 (l3r7FixtureComponent 3) **
        nativeBirth packet = l3r21NativeBirth side)
    resident side = case l3r21StampedSuffix side of
      (last ** scanned) => (MkL3R18ResidentBirth (l3r21NativeBirth side) last
        (replace {p = \site => GenerationTraceScan (the (DecEq Nat) %search) site
          (advanceGenerationEnvironment @{the (DecEq Nat) %search} (if side then 5 else 3)
            (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3)) (DPair.fst (l3r21BirthCut side)))
          (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side))))) last
          (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))}
          (afterBirth side) scanned) (sameStamp side)
        (present (l3r17ReadLiveTail {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
          (the (DecEq Nat) %search) (if side then 2 else 1)
          (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side)))))) (l3r21LiveTailObserved side)) ** Refl)
      where
        0 afterBirth : (order : Bool) -> (if order then 6 else 4) = S (if order then 5 else 3)
        afterBirth False = Refl
        afterBirth True = Refl

        0 sameStamp : (order : Bool) -> lookupCurrentGeneration @{the (DecEq Nat) %search}
          (if order then 2 else 1)
          (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord order)) =
            Just (MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3))
        sameStamp False = Refl
        sameStamp True = Refl

    0 aligned : {birthL : L3R17GeneratedBirth l3r14CrossedProtocol (l3r21RetainedCursor False)
      1 3 0 0 0 2 (l3r7FixtureComponent 3)} ->
      {birthR : L3R17GeneratedBirth l3r14CrossedProtocol (l3r21RetainedCursor True)
      2 5 0 0 0 2 (l3r7FixtureComponent 3)} ->
      birthL = l3r21NativeBirth False -> birthR = l3r21NativeBirth True ->
      L3R17AlignedBirth (L3R17BornGenerated birthL) (L3R17BornGenerated birthR)
    aligned Refl Refl = l3r21AlignedResidentBirths
