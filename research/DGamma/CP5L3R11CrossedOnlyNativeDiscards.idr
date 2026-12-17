module DGamma.CP5L3R11CrossedOnlyNativeDiscards

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6DiscardSideScan
import DGamma.CP5L3R6ScannerDiscardFromEmpty
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R10OriginalBirthAccounting
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| There are no foreign discarded stamps. Recover the scanner's own native
||| origin on the indicated original; C08 exhausts all such physical births.
public export
0 l3r11CrossedOnlyNativeDiscards : (side : Bool) -> {finalIndex : RegistrationIndexState Nat} ->
  L3R6DiscardSideScan (the (DecEq Nat) %search) 0
    (the (RegistrationIndexState Nat) DGamma.CP3.emptyRegistrationIndex)
    (DPair.fst (DPair.snd (l3r7FixtureReach side))) finalIndex ->
  (stamp : RegistrationGeneration Nat) -> Elem stamp (indexedDeletedGenerations finalIndex) ->
  Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]
l3r11CrossedOnlyNativeDiscards side accepted stamp member =
  case l3r6ScannerDiscardFromEmpty (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r7FixtureReach side))) accepted stamp member of
    (MkL3R6ScannerDiscardOrigin _ _ _
      (MkLocatedActionOccurrence before afterState earlier step suffix exact split) _ _ stamped _ _ _) =>
        replace {p = \generation => Elem generation
          [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]}
          (sym stamped)
          (l3r10OriginalBirthAccounting side
            (MkLocatedGeneratedRegistration before afterState earlier step suffix exact split))
