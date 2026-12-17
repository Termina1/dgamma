module DGamma.CP5L3R61AdvanceRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61ForwardPhysical
import DGamma.CP5L3R61ForwardRespects
import DGamma.CP5L3R61ForwardTransformation
import DGamma.CP5L3R61Run
import DGamma.CP5L3R61SnocRun
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend an exact word by this original success, then bridge back to its
||| actual successor. This is the successful-stage branch, not the prefix fold.
public export
0 l3r61AdvanceRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> {letters : List (L3R61Forward whole)} ->
  {source, middle : EffectState name key value world} ->
  L3R61Run whole letters source middle -> (label : L3R61Forward whole) ->
  (0 dictionary : forwardKeyEq label = keyEq) ->
  EffectStateRelated keyEq middle
    (projectEffectState @{forwardNameEq label} (actionBeforeState (forwardOccurrence label))) ->
  (image : EffectState name key value world **
    (L3R61Run whole (letters ++ [label]) source image,
     EffectStateRelated keyEq image
       (projectEffectState @{forwardNameEq label} (actionAfterState (forwardOccurrence label)))))
l3r61AdvanceRun {name} {key} {world} {value} keyEq {middle} retained label dictionary related =
  case l3r61ForwardPhysical label of
    (physical ** (actualRan, actualFrame)) =>
      case l3r51DefinedAgainstJust (replace {p = \seen => PartialRelated (EffectState name key value world)
        (EffectStateRelated keyEq) (runTraceEffectTransformation (l3r61ForwardTransformation label) middle) seen}
        actualRan (l3r61ForwardRespects keyEq label middle _ related)) of
        (image ** (ran, frame)) =>
          (image ** (l3r61SnocRun retained label ran, transitive (EffectStateEquivalence keyEq) frame (replace {p = \eq => EffectStateRelated eq physical
            (projectEffectState @{forwardNameEq label} (actionAfterState (forwardOccurrence label)))} dictionary actualFrame)))
