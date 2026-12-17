module DGamma.CP5L3R27FinalCellFromLocatedBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R23DropGenerationPrefix
import DGamma.CP5L3R26FrameStampedCell
import DGamma.CP5L3R26ReflectStampResidence
import DGamma.CP5L3R27SplitGenerationScan
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a located checked insertion and the uninterrupted residence of
||| its own current stamp. The actual final cell keeps both static fields;
||| in particular a Root insertion gives a literal final Root field.
public export
0 l3r27FinalCellFromLocatedBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finalState : SystemState name key value world error} ->
  {whole : Transitions initial finalState} ->
  {last : Nat} -> {live : GenerationEnvironment name} ->
  GenerationTraceScan nameEq Z [] whole last live ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  {child : name} -> {parent : Parent name} -> {component : Component key value world error} ->
  {stamp : RegistrationGeneration name} ->
  (birth : LocatedActionOccurrence (OInsert child parent component) whole) ->
  generationBirthOrdinal stamp = locatedActionOrdinal birth ->
  lookupCurrentGeneration @{nameEq} child live = Just stamp ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry finalState) = Just cell,
     fiberComponent cell = component, fiberParent cell = parent))
l3r27FinalCellFromLocatedBirth {name} {key} {world} {error} {value} {nameEq} {keyEq} {finalState}
  {last} {live} scanned aligned {child} {parent} {component} {stamp}
  (MkLocatedActionOccurrence _ _ prior edge rest shape split) stamped found =
    case l3r27SplitGenerationScan prior (MoreTransitions edge rest)
      (replace {p = \tape => GenerationTraceScan nameEq Z [] tape last live} (sym split) scanned) of
        (site ** _ ** (at, beforeScan, _)) =>
          case checkedBirth edge rest shape (snd (alignedAppendSplit prior (MoreTransitions edge rest)
            (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned))) of
              (freshFound, afterAligned) =>
                case l3r22ExtendLiveScan prior beforeScan edge rest of
                  (extended ** (appended, _, afterScan)) =>
                    case l3r26FrameStampedCell afterAligned
                      (l3r26ReflectStampResidence child stamp aligned extended (trans appended split) afterScan
                        (l3r23DropGenerationPrefix afterScan (replace {p = \tape => GenerationTraceScan nameEq Z [] tape last live}
                          (sym (trans appended split)) scanned))
                        (replace {p = \index => LT index (S site)}
                          (trans at (trans (plusZeroRightNeutral (transitionCount prior)) (sym stamped))) reflexive) found) of
                            (firstCell ** (firstFound, (finalCell ** (readback, sameComponent, sameParent)))) =>
                              (finalCell ** (readback,
                                trans sameComponent (cong fiberComponent (justInjective (trans (sym firstFound) freshFound))),
                                trans sameParent (cong fiberParent (justInjective (trans (sym firstFound) freshFound)))))
  where
    0 checkedBirth : {before, afterBirth : SystemState name key value world error} ->
      (birthEdge : Transition before afterBirth) -> (tail : Transitions afterBirth finalState) ->
      transitionAction birthEdge = OInsert child parent component ->
      AlignedTransitions name key world error value nameEq keyEq (MoreTransitions birthEdge tail) ->
      ( lookupFiber @{nameEq} child (registry afterBirth) = Just (freshFiber component parent),
        AlignedTransitions name key world error value nameEq keyEq tail )
    checkedBirth {before} {afterBirth} _ _ exact (AlignedStep op tag checked _ alignedTail) =
      (snd (l3r17FreshAtCheckedInsert nameEq keyEq child parent component before afterBirth tag
        (replace {p = \act => checkedApplyAction @{nameEq} @{keyEq} act before = Just (tag, afterBirth)} exact checked)),
       alignedTail)
