module DGamma.CP5L3R22ScanOpeningRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R11GeneratedLiveAdvance
import DGamma.CP5L3R22GeneratedOpeningKeys
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R22OpeningRows
import DGamma.CP5L3R22RowsThroughInsert
import DGamma.CP5L3R22RowsThroughOrdinary
import DGamma.CP5O20ActivationPositionStepSpike
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the opening invariant along the arbitrary accepted native prefix.
||| No input marker, activation roster or closed-episode inventory is needed.
public export
0 l3r22ScanOpeningRows :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {site : Nat} -> {index : RegistrationIndexState name} ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  L3R22IndexPrefix nameEq whole rest site index ->
  L3R22OpeningRows nameEq whole rest index
l3r22ScanOpeningRows aligned (L3R22AtOrigin _) = MkL3R22OpeningRows UniqueNil (\_, _, member => absurd member)
l3r22ScanOpeningRows aligned (L3R22PastOrdinary action edge rest shape ordinary prior) =
  l3r22RowsThroughOrdinary action edge rest shape prior aligned (l3r22ScanOpeningRows aligned prior)
l3r22ScanOpeningRows {nameEq}
  aligned (L3R22PastDeleted {site} {index} {child} {parent} {component} edge rest shape deleted prior) =
    l3r22RowsThroughInsert child (ChildOf parent) component edge rest shape prior aligned
      (fst (o20DeletedBirthKeepsActivationPosition nameEq site child parent component index))
      (fst (l3r11GeneratedLiveAdvance nameEq site child parent component index))
      (l3r22ScanOpeningRows aligned prior)
l3r22ScanOpeningRows {nameEq}
  aligned (L3R22PastRetained {site} {index} {child} {parent} {component} edge rest shape retained prior) =
    l3r22RowsThroughInsert child (ChildOf parent) component edge rest shape prior aligned
      (l3r22GeneratedOpeningKeys nameEq site child parent component index)
      (snd (l3r11GeneratedLiveAdvance nameEq site child parent component index))
      (l3r22ScanOpeningRows aligned prior)
