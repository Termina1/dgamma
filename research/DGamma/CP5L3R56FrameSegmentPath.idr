module DGamma.CP5L3R56FrameSegmentPath

import DGamma.Calculus
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FramePath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the actual measured R51 intervening segment as a path from
||| its physical anchor to its physical target, with original occurrences.
public export
0 l3r56FrameSegmentPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last, before, afterState : SystemState name key value world error} ->
  {whole : Transitions first last} -> {segment : Transitions before afterState} -> {width : Nat} ->
  L3R51MeasuredPrefix
    (\edge => Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor)) segment width ->
  (0 embedded : OccurrenceEmbedding segment whole) ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState)
l3r56FrameSegmentPath nameEq keyEq actor L3R51PrefixEnd embedded = L3R56Stay
l3r56FrameSegmentPath nameEq keyEq actor (L3R51PrefixStep {edge} role tail) embedded =
  l3r56ComposePath
    (l3r56FramePath nameEq keyEq actor edge (embedded edge OccursHere) role)
    (l3r56FrameSegmentPath nameEq keyEq actor tail (\hop, occurs => embedded hop (OccursLater occurs)))
