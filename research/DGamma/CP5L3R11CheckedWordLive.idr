module DGamma.CP5L3R11CheckedWordLive

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R11WordLiveEnvironment
import Decidable.Equality

%default total
%unbound_implicits off

||| Native certification of the word fold on the very tape named in the
||| checked word, with the computed live environment in the output index.
public export
0 l3r11CheckedWordLive :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (start : Nat) -> (live : GenerationEnvironment Nat) -> L3R7CheckedWord nameEq keyEq word tape ->
  (last : Nat ** GenerationTraceScan nameEq start live tape last
    (l3r11WordLiveEnvironment nameEq start live word))
l3r11CheckedWordLive start live L3R7CheckedEnd = (start ** GenerationTraceScanEnd)
l3r11CheckedWordLive {nameEq} {keyEq} start live
  (L3R7CheckedNext action tag checked actions tail checkedTail) =
    case l3r11CheckedWordLive (S start) (advanceGenerationEnvironment @{nameEq} start action live) checkedTail of
      (last ** scanned) => (last ** GenerationTraceScanStep (Fired nameEq keyEq action tag checked) tail scanned)
