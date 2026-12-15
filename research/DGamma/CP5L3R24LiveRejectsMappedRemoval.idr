module DGamma.CP5L3R24LiveRejectsMappedRemoval

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.CP5L3R24PacketRemovalNoReturn
import Decidable.Equality

%default total
%unbound_implicits off

||| Join the transported occurrence to the queried final row by exact
||| stamp. The two empty-origin scans recover the actor equality; no raw-name
||| transport or final endpoint relation is a premise.
public export
0 l3r24LiveRejectsMappedRemoval :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  GenerationTraceScan nameEq Z [] whole last finalLive ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} child finalLive = Just stamp ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole) ->
  generatedRemoval packet = True -> generatedCurrent packet = stamp -> Void
l3r24LiveRejectsMappedRemoval {nameEq} {finalLive} scanned child stamp found packet kind stamped =
  l3r24PacketRemovalNoReturn scanned packet kind
    (replace {p = \actor => lookupCurrentGeneration @{nameEq} actor finalLive = Just (generatedCurrent packet)}
      (trans (sym (l3r24EmptyScanStampOwner scanned child stamp found))
        (trans (cong generationName (sym stamped))
          (l3r24EmptyScanStampOwner (generatedScan packet) (generatedActor packet)
            (generatedCurrent packet) (generatedCurrentExact packet))))
      (trans found (cong Just (sym stamped))))
