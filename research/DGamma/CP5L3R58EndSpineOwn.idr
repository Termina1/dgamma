module DGamma.CP5L3R58EndSpineOwn

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionFrameCore
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FramePath
import DGamma.CP5L3R56PathOwnEntries
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R58EmptyFinishProjection
import DGamma.CP5L3R58SplitHeadOccurs
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At an empty cursor, continue the physical path through any remaining
||| Frames and a genuine empty Finish. At Done, the two stored Active
||| lookups read the same ordered table; there is no forward callback.
public export
0 l3r58EndSpineOwn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cursor, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {isolated : EffectState name key value world} -> {remaining : Transitions cursor last} ->
  (prior : Transitions first cursor) -> (0 split : appendTransitions prior remaining = whole) ->
  L3R48UndoSpine nameEq keyEq actor component view remaining [] startUndo endUndo ->
  L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} cursor) ->
  bindings (effectTables isolated actor) = bindings (effectTables (projectEffectState @{nameEq} last) actor)
l3r58EndSpineOwn {nameEq} {keyEq} {actor} prior split
    (L3R48SpineFrame _ _ _ _ _ {edge} {tail} role remaining) path =
  l3r58EndSpineOwn (appendTransitions prior (MoreTransitions edge NoTransitions))
    (l3r58AdvanceSplit prior edge tail split) remaining
    (l3r56ComposePath path (l3r56FramePath nameEq keyEq actor edge (l3r58SplitHeadOccurs prior edge tail split) role))
l3r58EndSpineOwn {nameEq} {keyEq} {actor} prior split
    (L3R48SpineEmptyFinish _ _ _ _ _ {tail} checked source _ remaining) path =
  l3r58EndSpineOwn (appendTransitions prior (MoreTransitions (Fired nameEq keyEq (LAdvance actor) LFinishTag checked) NoTransitions))
    (l3r58AdvanceSplit prior (Fired nameEq keyEq (LAdvance actor) LFinishTag checked) tail split) remaining
    (l3r56ComposePath path (L3R56Bridge (l3r58EmptyFinishProjection nameEq keyEq actor checked source) L3R56Stay))
l3r58EndSpineOwn {nameEq} {actor} {component} {view} {cursor} {last} _ _
    (L3R48SpineDone _ _ _ _ _ {parent} {bit} {endBit} {table} {undo} _ source target) path =
  trans (l3r56PathOwnEntries path)
    (trans (cong bindings (projectedActorTable nameEq actor cursor (MkFiber component parent bit table (Active undo view)) source))
      (sym (cong bindings (projectedActorTable nameEq actor last (MkFiber component parent endBit table (Active undo view)) target))))
