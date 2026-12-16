module DGamma.CP5L3R68UpstreamImage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R23ClosingCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence found by following just the observed source parent's upstream
||| birth. A matched birth is a candidate on the other tape, not evidence
||| that it is the other observed parent. The closing arm has no mate field.
public export
data L3R68UpstreamImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (history : RegistrationGenerationBijection name) ->
  {initialL, endL, initialR, endR : SystemState name key value world error} ->
  {tapeL : Transitions initialL endL} -> (tapeR : Transitions initialR endR) ->
  {actor : name} -> {stamp : RegistrationGeneration name} ->
  (observed : CurrentGenerationBirth name key world error value tapeL actor stamp) -> Type where
  L3R68RootImage :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {history : RegistrationGenerationBijection name} ->
    {initialL, endL, initialR, endR : SystemState name key value world error} ->
    {tapeL : Transitions initialL endL} -> {tapeR : Transitions initialR endR} ->
    {actor : name} -> {stamp : RegistrationGeneration name} ->
    {observed : CurrentGenerationBirth name key world error value tapeL actor stamp} ->
    currentBirthParent observed = Root ->
    (peer : LocatedActionOccurrence (OInsert actor Root (currentBirthComponent observed)) tapeR) ->
    generationForward history stamp = locatedRegistrationGeneration peer ->
    L3R68UpstreamImage nameEq history tapeR observed
  L3R68RetainedImage :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {history : RegistrationGenerationBijection name} ->
    {initialL, endL, initialR, endR : SystemState name key value world error} ->
    {tapeL : Transitions initialL endL} -> {tapeR : Transitions initialR endR} ->
    {actor : name} -> {stamp : RegistrationGeneration name} ->
    {observed : CurrentGenerationBirth name key world error value tapeL actor stamp} ->
    (eventL, eventR : RegistrationEvent name key world error value) ->
    L3R22RetainedCut nameEq tapeL eventL -> L3R22RetainedCut nameEq tapeR eventR ->
    eventChildGeneration eventL = stamp -> RegistrationEventMatch history eventL eventR ->
    L3R68UpstreamImage nameEq history tapeR observed
  L3R68ClosingSource :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {history : RegistrationGenerationBijection name} ->
    {initialL, endL, initialR, endR : SystemState name key value world error} ->
    {tapeL : Transitions initialL endL} -> {tapeR : Transitions initialR endR} ->
    {actor : name} -> {stamp : RegistrationGeneration name} ->
    {observed : CurrentGenerationBirth name key world error value tapeL actor stamp} ->
    (ancestor : name) -> currentBirthParent observed = ChildOf ancestor ->
    L3R23ClosingCut nameEq tapeL actor ancestor (currentBirthComponent observed) (generationBirthOrdinal stamp) ->
    L3R68UpstreamImage nameEq history tapeR observed
