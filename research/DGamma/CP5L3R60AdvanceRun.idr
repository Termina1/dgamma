module DGamma.CP5L3R60AdvanceRun

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP4RecoveryEffectRespect
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60ForwardPhysical
import DGamma.CP5L3R60ForwardRespects
import DGamma.CP5L3R60ForwardTransformation
import DGamma.CP5L3R60Run
import DGamma.CP5L3R60SnocRun
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend an exact word by this original success, then bridge back to its
||| actual successor. This is the successful-stage branch, not the prefix fold.
public export
0 l3r60AdvanceRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> {letters : List (L3R60Forward whole)} ->
  {source, middle : EffectState name key value world} ->
  L3R60Run whole letters source middle -> (label : L3R60Forward whole) ->
  EffectStateRelated keyEq middle
    (projectEffectState @{forwardNameEq label} (actionBeforeState (atYieldOccurrence (forwardYield label)))) ->
  (image : EffectState name key value world **
    (L3R60Run whole (letters ++ [label]) source image,
     EffectStateRelated keyEq image
       (projectEffectState @{forwardNameEq label} (actionAfterState (atYieldOccurrence (forwardYield label))))))
l3r60AdvanceRun {name} {key} {world} {value} keyEq {middle} retained label related =
  case l3r60ForwardPhysical keyEq label of
    (physical ** (actualRan, actualFrame)) =>
      case l3r51DefinedAgainstJust (replace {p = \seen => PartialRelated (EffectState name key value world)
        (EffectStateRelated keyEq) (runTraceEffectTransformation (l3r60ForwardTransformation label) middle) seen}
        actualRan (l3r60ForwardRespects keyEq label middle _ related)) of
        (image ** (ran, frame)) =>
          (image ** (l3r60SnocRun retained label ran, transitive (EffectStateEquivalence keyEq) frame actualFrame))
