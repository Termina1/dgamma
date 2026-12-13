module DGamma.CP5L3R4LocateSelection

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R4LocatedSelection
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a real derivation's original-coordinate withdrawal history to
||| the exact selected occurrence, retaining every earlier pullback.
export
0 l3r4LocateSelection :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  (derivation : ClosingFreeDeletionDerivation name key world error value protocol nameEq keyEq source target) ->
  (stamp : RegistrationGeneration name) ->
  Elem stamp (closingFreeDeletionGenerations derivation) ->
  L3R4LocatedSelection derivation stamp
l3r4LocateSelection (ClosingFreeDeletionDone trace) stamp member = absurd member
l3r4LocateSelection (ClosingFreeDeletionStep trace premises candidate step target rest) stamp member =
  case splitMember (selectedRegistrations candidate) _ member of
    Left selected => Left selected
    Right after =>
      case inverseImage
        {f = generationBackward (deletionProducerGenerationRenaming (deletionProducerCapital step))}
        {items = closingFreeDeletionGenerations rest} after of
        (later ** (exact, tailMember)) => Right (later ** (exact, l3r4LocateSelection rest later tailMember))
  where
    0 splitMember : {a : Type} -> {item : a} -> (left, right : List a) ->
      Elem item (left ++ right) -> Either (Elem item left) (Elem item right)
    splitMember [] right found = Right found
    splitMember (head :: tail) right Here = Left Here
    splitMember (head :: tail) right (There found) =
      case splitMember tail right found of
        Left leftIn => Left (There leftIn)
        Right rightIn => Right rightIn

    0 inverseImage : {a, b : Type} -> {f : a -> b} -> {items : List a} -> {image : b} ->
      Elem image (map f items) -> (item : a ** (f item = image, Elem item items))
    inverseImage {items = item :: rest} Here = (item ** (Refl, Here))
    inverseImage {items = item :: rest} (There found) =
      case inverseImage found of
        (kept ** (exact, tailIn)) => (kept ** (exact, There tailIn))
