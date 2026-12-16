module DGamma.CP5L3R21LiveTailObserved

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R17ReadLiveTail
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Inspect every target registry on the exact native post-birth suffix.
||| No endpoint-only or same-raw-name test can replace this scan.
public export
0 l3r21LiveTailObserved : (side : Bool) ->
  isJust (l3r17ReadLiveTail {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (if side then 2 else 1)
    (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side)))))) = True
l3r21LiveTailObserved False = Refl
l3r21LiveTailObserved True = Refl
