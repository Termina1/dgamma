module DGamma.CP5L3R56PhysicalForeignPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4DeletionFrameCore
import DGamma.CP4DeletionFrames
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R51ProjectionDecEq
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On a physical foreign edge the actual Table-1 map is defined. The
||| two physical projections need not use the edge's dictionaries; the
||| path bridges to its source and from its actual mapped image.
public export
0 l3r56PhysicalForeignPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, before, afterState : SystemState name key value world error} -> {whole : Transitions first last} ->
  (edge : Transition before afterState) -> (0 occurs : OccursIn edge whole) ->
  (0 foreignActor : Not (actor = actionOwner (transitionAction edge))) ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r56PhysicalForeignPath nameEq keyEq actor {before} {afterState}
    (Fired edgeNameEq edgeKeyEq action tag checked) occurs foreignActor =
  case actualTransitionEffectFrame edgeNameEq edgeKeyEq action tag before afterState checked of
    MkActualEffectFrame framed => case l3r51DefinedAgainstJust framed of
      (_ ** (runs, related)) => L3R56Bridge (l3r51ProjectionDecEq keyEq nameEq edgeNameEq before)
        (L3R56Actual before afterState edgeNameEq edgeKeyEq action tag checked occurs foreignActor runs
          (L3R56Bridge (MkEffectStateRelated (ambientExact related) (tablesExact related))
            (L3R56Bridge (l3r51ProjectionDecEq keyEq edgeNameEq nameEq afterState) L3R56Stay)))
