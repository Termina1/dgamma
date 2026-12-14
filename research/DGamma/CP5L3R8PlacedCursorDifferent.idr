module DGamma.CP5L3R8PlacedCursorDifferent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R8ClosedCursorPlacement
import DGamma.CP5L3R8YieldCursorAt
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Distinct provenance tags separate the ACTUAL cursor observations on
||| both sides of their own checked Inserts. This does not separate catalog
||| images, compare physical ordinals, or claim a post-insert callback ran.
export
0 l3r8PlacedCursorDifferent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {stampL, stampR : RegistrationGeneration name} ->
  {closedL : DeletedGenerationClassification name key world error value nameEq left stampL} ->
  {closedR : DeletedGenerationClassification name key world error value nameEq right stampR} ->
  (placementL : L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq left stampL closedL) ->
  (placementR : L3R8ClosedCursorPlacement name key world error value protocol nameEq keyEq right stampR closedR) ->
  (0 different : Not (yieldTag (locatedYield placementL) = yieldTag (locatedYield placementR))) ->
  ( Not (l3r8YieldCursorAt nameEq (deletedParent closedL) (registrationBefore (deletedOccurrence closedL)) =
         l3r8YieldCursorAt nameEq (deletedParent closedR) (registrationBefore (deletedOccurrence closedR))),
    Not (l3r8YieldCursorAt nameEq (deletedParent closedL) (registrationAfter (deletedOccurrence closedL)) =
         l3r8YieldCursorAt nameEq (deletedParent closedR) (registrationAfter (deletedOccurrence closedR))))
l3r8PlacedCursorDifferent {nameEq} {closedL} {closedR} placementL placementR different =
  (atSource, \same => atSource (trans (sym (targetCursorExact placementL)) (trans same (targetCursorExact placementR))))
  where
    0 atSource : Not (l3r8YieldCursorAt nameEq (deletedParent closedL) (registrationBefore (deletedOccurrence closedL)) =
        l3r8YieldCursorAt nameEq (deletedParent closedR) (registrationBefore (deletedOccurrence closedR)))
    atSource same = different (justInjective (fst (consInjective (cong snd
      (justInjective (trans (sym (sourceCursorExact placementL)) (trans same (sourceCursorExact placementR))))))))
