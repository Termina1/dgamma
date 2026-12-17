module DGamma.CP5L3R21StampedSuffix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native generation scan on the very suffix used by the residence test.
||| Its final environment is the one independently computed from the whole
||| original tape's action word.
public export
0 l3r21StampedSuffix : (side : Bool) ->
  (last : Nat ** GenerationTraceScan (the (DecEq Nat) %search) (if side then 6 else 4)
    (advanceGenerationEnvironment @{the (DecEq Nat) %search} (if side then 5 else 3)
      (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3))
      (DPair.fst (l3r21BirthCut side)))
    (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side))))) last
    (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord side)))
l3r21StampedSuffix side = case l3r11CheckedWordLive (if side then 6 else 4)
  (advanceGenerationEnvironment @{the (DecEq Nat) %search} (if side then 5 else 3)
    (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3)) (DPair.fst (l3r21BirthCut side)))
  (cutWord (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side))))) of
    (last ** scanned) => (last ** replace {p = GenerationTraceScan (the (DecEq Nat) %search) (if side then 6 else 4)
      (advanceGenerationEnvironment @{the (DecEq Nat) %search} (if side then 5 else 3)
        (OInsert (if side then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3)) (DPair.fst (l3r21BirthCut side)))
      (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side))))) last}
      (sameEnd side) scanned)
  where
    0 sameEnd : (order : Bool) ->
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) (if order then 6 else 4)
        (advanceGenerationEnvironment @{the (DecEq Nat) %search} (if order then 5 else 3)
          (OInsert (if order then 2 else 1) (ChildOf 0) (l3r7FixtureComponent 3)) (DPair.fst (l3r21BirthCut order)))
        (drop (if order then 6 else 4) (l3r21RetainedWord order)) =
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord order)
    sameEnd False = Refl
    sameEnd True = Refl
