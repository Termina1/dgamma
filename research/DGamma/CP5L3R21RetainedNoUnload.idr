module DGamma.CP5L3R21RetainedNoUnload

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21NoUnloadWord
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Quantifiers
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root0's birth episode has no later unload on either actual suffix.
||| This is evidence for retention, not a check of the final fiber alone.
public export
0 l3r21RetainedNoUnload : (side : Bool) ->
  NoParentUnload 0 (cutTape (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side)))))
l3r21RetainedNoUnload side = l3r21NoUnloadWord 0
  (cutWord (l3r15PopCursor (DPair.fst (DPair.snd (l3r21BirthCut side))))) (exclusions side)
  where
    0 advance : {owner : Nat} -> Not (the (Action Nat Void (const Unit) Unit Void) (LAdvance owner) = LUnload 0)
    advance Refl impossible

    0 begin : {owner : Nat} -> Not (the (Action Nat Void (const Unit) Unit Void) (LBegin owner) = LUnload 0)
    begin Refl impossible

    0 exclusions : (order : Bool) -> All
      (\action => Not (action = LUnload 0)) (drop (if order then 6 else 4) (l3r21RetainedWord order))
    exclusions False = [advance, advance, begin, advance, begin, advance]
    exclusions True = [advance, advance, begin, advance]
