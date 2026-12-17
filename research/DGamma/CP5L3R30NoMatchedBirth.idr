module DGamma.CP5L3R30NoMatchedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17FrameGeneratedBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18MatchedResidentComponents
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R30RightLiveNames
import DGamma.CP5L3R30RightTwoMismatch
import DGamma.CP5L3R30RightZeroNotChild
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust every possible R18 right peer. Its own resident stamp restricts
||| the coordinate to 0 or 2; its parent field rules out 0 and its matched
||| component rules out 2. No renaming or confluence conclusion is needed.
public export
0 l3r30NoMatchedBirth :
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {left : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) opsL
    (DPair.fst (l3r7FixtureReach False))} ->
  {right : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search) opsR
    (DPair.fst l3r28RightReach)} ->
  {liveL, liveR : GenerationEnvironment Nat} ->
  (actor : Nat) -> liveR = [(0, MkRegistrationGeneration 0 0), (2, MkRegistrationGeneration 2 4)] ->
  Not (L3R18MatchedResidentBirth protocol left right liveL liveR 1 actor 2)
l3r30NoMatchedBirth actor actual paired =
  case l3r30RightLiveNames actor
    (trans (sym (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} actor) actual))
      (sameStamp (rightResident paired))) of
    Left root => case l3r17FrameGeneratedBirth (nativeBirth (rightResident paired)) (unbroken (rightResident paired)) of
      (cell ** (found, _, child)) => l3r30RightZeroNotChild (rightParent paired) cell
        (trans (sym (cong (\key => lookupFiber @{the (DecEq Nat) %search} key (registry (DPair.fst l3r28RightReach))) root)) found)
        child
    Right second => l3r30RightTwoMismatch (trans (l3r18MatchedResidentComponents paired)
      (cong (\key => map fiberComponent
        (lookupFiber @{the (DecEq Nat) %search} key (registry (DPair.fst l3r28RightReach)))) second))
