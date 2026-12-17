module DGamma.CP5L3R11CrossedEveryClosedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10OriginalBirthAccounting
import DGamma.CP5L3R10ProjectionClosedBirths
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exhaust all original generated sites by C08, then attach the native C25
||| closing classification to the very stamp read at that site.
public export
0 l3r11CrossedEveryClosedBirth : (side : Bool) ->
  {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (occurred : LocatedGeneratedRegistration child parent component
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  DeletedGenerationClassification Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) (registrationGeneration occurred)
l3r11CrossedEveryClosedBirth side occurred =
  l3r10ProjectionClosedBirths side (registrationGeneration occurred)
    (l3r10OriginalBirthAccounting side occurred)
