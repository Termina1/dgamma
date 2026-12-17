module DGamma.CP5L3R8AncestryAgreement

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8DiscardCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact equality asked for at each visited historical level if a global
||| original endpoint solution exists. This family makes no claim that raw
||| ancestry alone gives any of these equalities.
public export
0 L3R8AncestryAgreement :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {mapping : RegistrationGenerationBijection name} -> {stampL, stampR : RegistrationGeneration name} ->
  L3R8DiscardAncestry name key world error value nameEq left right mapping stampL stampR -> Type
L3R8AncestryAgreement {mapping} (L3R8ReachedBirthComparison cutL cutR _) =
  ( deletedComponent (cutClosing cutL) = deletedComponent (cutClosing cutR),
    generationForward mapping (activationParentGeneration (discardActivation (cutOrigin cutL))) =
      activationParentGeneration (discardActivation (cutOrigin cutR)))
L3R8AncestryAgreement {mapping} (L3R8DescendBothDiscards cutL cutR _ earlier) =
  ( deletedComponent (cutClosing cutL) = deletedComponent (cutClosing cutR),
    generationForward mapping (activationParentGeneration (discardActivation (cutOrigin cutL))) =
      activationParentGeneration (discardActivation (cutOrigin cutR)),
    L3R8AncestryAgreement earlier)
