module DGamma.CP5L3R34RightUnbroken

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R34RightBirthCut
import DGamma.CP5L3R34RightCursor
import DGamma.CP5L3R34RightLiveObserved
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Consume the observed read of the actual post-birth registry chain.
public export
0 l3r34RightUnbroken : L3R17LiveTail (the (DecEq Nat) %search) 2
  (cutTape (l3r15PopCursor (DPair.fst (DPair.snd l3r34RightBirthCut))))
l3r34RightUnbroken = present (l3r17ReadLiveTail
  {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
  (the (DecEq Nat) %search) 2
  (cutTape (l3r15PopCursor (DPair.fst (DPair.snd l3r34RightBirthCut))))) l3r34RightLiveObserved
  where
    0 present : {answer : Type} -> (observed : Maybe answer) ->
      (0 found : isJust observed = True) -> answer
    present (Just success) _ = success
    present Nothing Refl impossible
