module DGamma.CP5L3R25FrameParentAtBirth

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At the checked child birth, the parent stamp is already present and
||| the child key is absent. Thus inserting the child cannot replace the
||| parent stamp; the same checked edge returns the fresh child cell.
public export
0 l3r25FrameParentAtBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, before, afterState, end : SystemState name key value world error} ->
  {edge : Transition before afterState} -> {rest : Transitions afterState end} ->
  {site : Nat} -> {live : GenerationEnvironment name} ->
  (prior : Transitions initial before) -> GenerationTraceScan nameEq Z [] prior site live ->
  AlignedTransitions name key world error value nameEq keyEq prior ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions edge rest) ->
  (child, parent : name) -> (component : Component key value world error) ->
  transitionAction edge = OInsert child (ChildOf parent) component ->
  (parentStamp : RegistrationGeneration name) -> lookupCurrentGeneration @{nameEq} parent live = Just parentStamp ->
  ( lookupFiber @{nameEq} child (registry afterState) = Just (freshFiber component (ChildOf parent)),
    lookupCurrentGeneration @{nameEq} parent (advanceGenerationEnvironment @{nameEq} site (transitionAction edge) live) = Just parentStamp )
l3r25FrameParentAtBirth {name} {key} {world} {error} {value} {nameEq} {keyEq} {before} {afterState} {site} {live}
  prior scanned beforeAligned (AlignedStep op tag checked _ _) child parent component shape parentStamp atSource =
    case currentFiberFromEmptyScan name key world error value nameEq keyEq prior site live scanned beforeAligned parent parentStamp atSource of
      (_ ** parentFound) =>
        case l3r17FreshAtCheckedInsert nameEq keyEq child (ChildOf parent) component before afterState tag
          (replace {p = \action => checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)} shape checked) of
          (absent, freshFound) => (freshFound,
            rewrite shape in trans (lookupAdvanceGenerationOther nameEq site (OInsert child (ChildOf parent) component)
              parent (\same => nothingIsNotJust (trans (sym absent)
                (trans (cong (\owner => lookupFiber @{nameEq} owner (registry before)) (sym same)) parentFound))) live) atSource)
