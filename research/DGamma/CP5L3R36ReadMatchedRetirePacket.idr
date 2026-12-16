module DGamma.CP5L3R36ReadMatchedRetirePacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.CP5L3R36PacketRetireForcesTrue
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Use two authentic stamp lookups to identify the transported actor with
||| the queried final actor. No current raw-name inverse is needed here.
public export
0 l3r36ReadMatchedRetirePacket :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  GenerationTraceScan nameEq Z [] whole last finalLive ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor finalLive = Just stamp ->
  (finalCell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry end) = Just finalCell ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole) ->
  generatedRemoval packet = False -> generatedCurrent packet = stamp -> retired finalCell = True
l3r36ReadMatchedRetirePacket {nameEq} {end} {finalLive} aligned full actor stamp atStamp finalCell found packet kind stamped =
  readAt (trans (sym (l3r24EmptyScanStampOwner full actor stamp atStamp))
    (trans (cong generationName (sym stamped))
      (l3r24EmptyScanStampOwner (generatedScan packet) (generatedActor packet)
        (generatedCurrent packet) (generatedCurrentExact packet))))
  where
    0 readAt : actor = generatedActor packet -> retired finalCell = True
    readAt same = l3r36PacketRetireForcesTrue aligned full packet kind
      (trans (sym (cong (\a => lookupCurrentGeneration @{nameEq} a finalLive) same))
        (trans atStamp (cong Just (sym stamped))))
      finalCell (trans (sym (cong (\a => lookupFiber @{nameEq} a (registry end)) same)) found)
