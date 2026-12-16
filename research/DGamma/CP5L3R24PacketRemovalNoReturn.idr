module DGamma.CP5L3R24PacketRemovalNoReturn

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R8A9AfterGenerationBirth
import DGamma.CP5L3R24LocatedRemoveForcesNewer
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A real generated removal excludes its own stamp, not all generations of
||| that raw actor. This uses the occurrence packet but no A9 correspondence.
public export
0 l3r24PacketRemovalNoReturn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  GenerationTraceScan nameEq Z [] whole last finalLive ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole) ->
  generatedRemoval packet = True ->
  Not (lookupCurrentGeneration @{nameEq} (generatedActor packet) finalLive = Just (generatedCurrent packet))
l3r24PacketRemovalNoReturn full (MkLocatedGeneratedOrchestration _ False _ _ _ _ _ _ _ _ _ _) kind _ =
  case kind of Refl impossible
l3r24PacketRemovalNoReturn {nameEq} full
  (MkLocatedGeneratedOrchestration child True occurrence cell parent found owned site live scanned stamp current) _ finalFound =
    LTImpliesNotGTE
      (l3r8A9AfterGenerationBirth nameEq
        (MkLocatedGeneratedOrchestration child True occurrence cell parent found owned site live scanned stamp current))
      (lteSuccLeft (l3r24LocatedRemoveForcesNewer child occurrence scanned full stamp finalFound))
