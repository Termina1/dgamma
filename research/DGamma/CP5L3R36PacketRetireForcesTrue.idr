module DGamma.CP5L3R36PacketRetireForcesTrue

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R8A9AfterGenerationBirth
import DGamma.CP5L3R13ScanOrdinal
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R26ReflectStampResidence
import DGamma.CP5L3R36RetiredThroughLiveTail
import DGamma.CP5L3R36StampPathLiveTail
import DGamma.CP5RetirementHistorySpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume the transported packet at its own physical edge. The current
||| birth at the edge already predates it, and that exact stamp is final.
||| Reflect it across the actual successor suffix before propagating True.
public export
0 l3r36PacketRetireForcesTrue :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {whole : Transitions initial end} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  GenerationTraceScan nameEq Z [] whole last finalLive ->
  (packet : LocatedGeneratedOrchestration name key world error value nameEq whole) ->
  generatedRemoval packet = False ->
  lookupCurrentGeneration @{nameEq} (generatedActor packet) finalLive = Just (generatedCurrent packet) ->
  (finalCell : Fiber name key value world error) ->
  lookupFiber @{nameEq} (generatedActor packet) (registry end) = Just finalCell -> retired finalCell = True
l3r36PacketRetireForcesTrue _ _ (MkLocatedGeneratedOrchestration _ True _ _ _ _ _ _ _ _ _ _) kind _ _ _ =
  case kind of Refl impossible
l3r36PacketRetireForcesTrue {name} {key} {world} {error} {value} {nameEq} {keyEq} {whole} {last} {finalLive}
  aligned full packet@(MkLocatedGeneratedOrchestration actor False occurrence _ _ _ _ site live scanned stamp _) _ atStamp finalCell atFinal =
    consume occurrence (l3r8A9AfterGenerationBirth nameEq packet) scanned
  where
    0 consume : (retirement : LocatedActionOccurrence (ORetire actor) whole) ->
      LT (generationBirthOrdinal stamp) (locatedActionOrdinal retirement) ->
      GenerationTraceScan nameEq Z [] (beforeActionOccurrence retirement) site live -> retired finalCell = True
    consume (MkLocatedActionOccurrence before afterState prior edge rest exact split) older beforeScan =
      case l3r22ExtendLiveScan prior beforeScan edge rest of
        (extended ** (appended, _, successorScan)) =>
          case l3r36StampPathLiveTail (l3r26ReflectStampResidence actor stamp aligned extended (trans appended split)
            successorScan
            (l3r23DropGenerationPrefix successorScan
              (replace {p = \tape => GenerationTraceScan nameEq Z [] tape last finalLive} (sym (trans appended split)) full))
            (replace {p = \at => LT (generationBirthOrdinal stamp) (S at)} (sym (l3r13ScanOrdinal beforeScan)) (lteSuccRight older)) atStamp) of
              (_ ** (_, continuous)) =>
                case rawRetireTarget name key world error value nameEq keyEq actor before afterState (transitionTag edge)
                  (retirementAlignedLocatedRaw name key world error value nameEq keyEq whole aligned (ORetire actor)
                    (MkLocatedActionOccurrence before afterState prior edge rest exact split)) of
                  (retiredCell ** (setFound, applied)) => l3r36RetiredThroughLiveTail actor
                    (snd (alignedAppendSplit extended rest
                      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (trans appended split)) aligned)))
                    continuous retiredCell finalCell setFound atFinal applied
