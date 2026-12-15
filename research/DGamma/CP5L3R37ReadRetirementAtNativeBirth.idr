module DGamma.CP5L3R37ReadRetirementAtNativeBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R26ReflectStampResidence
import DGamma.CP5L3R27SplitGenerationScan
import DGamma.CP5L3R36LocateStampedSuffixRetire
import DGamma.CP5L3R36NativeActionOccurs
import DGamma.CP5L3R36RetiredHasSuffixCause
import DGamma.CP5L3R36RetirementAtOriginal
import DGamma.CP5L3R36StampPathLiveTail
import DGamma.CP5L3R37FreshAtNativeBirth
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Tape-native adapter to R36: derive uninterrupted residence from the
||| exact old final stamp; obtain the initially false bit from the checked
||| fresh insertion. No R18 cursor, matching, or supplied retirement cause.
public export
0 l3r37ReadRetirementAtNativeBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {last : Nat} -> {live : GenerationEnvironment name} ->
  {child, parent : name} -> {component : Component key value world error} ->
  GenerationTraceScan nameEq Z [] tape last live ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  lookupCurrentGeneration @{nameEq} child live = Just (registrationGeneration birth) ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} child (registry end) = Just cell ->
  L3R36RetirementAtOriginal nameEq keyEq tape live child (registrationGeneration birth) cell
l3r37ReadRetirementAtNativeBirth {nameEq} {keyEq} {tape} {last} {live} {child} {parent} {component}
    scanned aligned (MkLocatedGeneratedRegistration before afterState prior edge rest birthAction split) current cell found =
  MkL3R36RetirementAtOriginal aligned last scanned current found locate
  where
    0 locate : retired cell = True ->
      (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
        (generatedRemoval packet = False, generatedCurrent packet = MkRegistrationGeneration child (transitionCount prior), generatedActor packet = child))
    locate applied = case l3r37FreshAtNativeBirth aligned
      (MkLocatedGeneratedRegistration before afterState prior edge rest birthAction split) of
      (freshFound, alignedTail) => case l3r27SplitGenerationScan prior (MoreTransitions edge rest)
        (replace {p = \original => GenerationTraceScan nameEq Z [] original last live} (sym split) scanned) of
          (site ** _ ** (at, sourceScan, _)) => case l3r22ExtendLiveScan prior sourceScan edge rest of
            (extended ** (appended, _, successor)) => consume applied freshFound alignedTail extended
              (trans appended split) successor
              (replace {p = \index => LT index (S site)}
                (trans at (plusZeroRightNeutral (transitionCount prior))) reflexive)
      where
        0 consume : {site : Nat} -> {atLive : GenerationEnvironment name} ->
          retired cell = True ->
          lookupFiber @{nameEq} child (registry (afterState)) = Just (freshFiber component (ChildOf parent)) ->
          AlignedTransitions name key world error value nameEq keyEq rest ->
          (extended : Transitions initial (afterState)) -> appendTransitions extended rest = tape ->
          GenerationTraceScan nameEq Z [] extended site atLive -> LT (transitionCount prior) site ->
          (packet : LocatedGeneratedOrchestration name key world error value nameEq tape **
            (generatedRemoval packet = False, generatedCurrent packet = MkRegistrationGeneration child (transitionCount prior), generatedActor packet = child))
        consume applied freshFound alignedTail extended joined afterScan earlier =
          case l3r23DropGenerationPrefix afterScan
            (replace {p = \original => GenerationTraceScan nameEq Z [] original last live} (sym joined) scanned) of
            tailScan =>
              case l3r36StampPathLiveTail (l3r26ReflectStampResidence child (MkRegistrationGeneration child (transitionCount prior))
                aligned extended joined afterScan tailScan earlier current) of
                  (_ ** (_, continuous)) => l3r36LocateStampedSuffixRetire child parent (MkRegistrationGeneration child (transitionCount prior))
                    extended joined afterScan tailScan earlier current alignedTail continuous
                    (freshFiber component (ChildOf parent)) freshFound Refl
                    (l3r36NativeActionOccurs (l3r36RetiredHasSuffixCause nameEq keyEq rest alignedTail child
                      (freshFiber component (ChildOf parent)) cell freshFound Refl found applied))
