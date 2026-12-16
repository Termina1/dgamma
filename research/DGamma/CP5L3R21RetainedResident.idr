module DGamma.CP5L3R21RetainedResident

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
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import DGamma.CP5L3R18ResidentBirth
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

||| Native ancestry plus uninterrupted residence of the demanded generation
||| up to its actual final stamp, independently on each original.
public export
0 l3r21RetainedResident : (side : Bool) ->
  L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor side)
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))
    (if side then 2 else 1) (if side then 5 else 3) 0 0 0 2 (l3r7FixtureComponent 3)
l3r21RetainedResident side = case l3r21StampedSuffix side of
  (last ** scanned) => MkL3R18ResidentBirth (l3r21NativeBirth side) last
    (replace {p = \site => GenerationTraceScan (the (DecEq Nat) %search) site
      (advanceGenerationEnvironment @{the (DecEq Nat) %search} (if side then 5 else 3)
        (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3)) (DPair.fst (l3r21BirthCut side)))
      (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side))))) last
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side))}
      (afterBirth side) scanned) (sameStamp side)
    (present (l3r17ReadLiveTail {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) (if side then 2 else 1)
      (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side)))))) (l3r21LiveTailObserved side))
  where
    0 present : {answer : Type} -> (observed : Maybe answer) -> (0 readback : isJust observed = True) -> answer
    present (Just resident) _ = resident
    present Nothing Refl impossible

    0 afterBirth : (order : Bool) -> (if order then 6 else 4) = S (if order then 5 else 3)
    afterBirth False = Refl
    afterBirth True = Refl

    0 sameStamp : (order : Bool) -> lookupCurrentGeneration @{the (DecEq Nat) %search}
      (if order then 2 else 1)
      (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord order)) =
        Just (MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3))
    sameStamp False = Refl
    sameStamp True = Refl
