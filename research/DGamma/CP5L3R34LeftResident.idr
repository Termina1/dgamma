module DGamma.CP5L3R34LeftResident

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11CheckedWordLive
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
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21LiveTailObserved
import DGamma.CP5L3R21NativeBirth
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R21StampedSuffix
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Assemble residence from the unchanged left original's native birth,
||| stamped suffix and observed registry chain, with no tape equality.
public export
0 l3r34LeftResident : (packet : L3R18ResidentBirth l3r14CrossedProtocol (l3r21RetainedCursor True)
  [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]
  2 5 0 0 0 2 (l3r7FixtureComponent 3) ** nativeBirth packet = l3r21NativeBirth True)
l3r34LeftResident = case l3r21StampedSuffix True of
  (last ** scanned) => (MkL3R18ResidentBirth (l3r21NativeBirth True) last scanned Refl
    (present (l3r17ReadLiveTail
      {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) 2
      (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut True))))))
      (l3r21LiveTailObserved True)) ** Refl)
  where
    0 present : {answer : Type} -> (observed : Maybe answer) ->
      (0 found : isJust observed = True) -> answer
    present (Just success) _ = success
    present Nothing Refl impossible
