module DGamma.CP5L3R61EraseClosedBlock

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionOwners
import DGamma.CP5L3R61PullUnload
import DGamma.CP5L3R61Run
import DGamma.CP5L3R61RunTransport
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Conditional cutting rule. The isolated selected block plus the actual
||| Unload must recover the common origin; this lemma does not produce that
||| identity. The complement survives with every original label and order.
public export
0 l3r61EraseClosedBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (keyEq : DecEq key) -> TraceIndependent name key world error value keyEq whole ->
  (closing : L3R60Unload whole) -> {letters, selected, complement : List (L3R61Forward whole)} ->
  {origin, cut, grouped, afterClose, recovered : EffectState name key value world} ->
  L3R61Partition (unloadActor closing) letters selected complement ->
  L3R61Run whole selected origin cut -> L3R61Run whole complement cut grouped ->
  (0 actualRan : runTraceEffectTransformation (l3r60UnloadTransformation closing) grouped = Just afterClose) ->
  (0 isolatedRan : runTraceEffectTransformation (l3r60UnloadTransformation closing) cut = Just recovered) ->
  (0 recoveredOrigin : EffectStateRelated keyEq recovered origin) ->
  (finalImage : EffectState name key value world **
    (L3R61Run whole complement origin finalImage, EffectStateRelated keyEq finalImage afterClose))
l3r61EraseClosedBlock keyEq independent closing partitioned selectedRun complementRun actualRan isolatedRan recoveredOrigin =
  case l3r61PartitionOwners partitioned of
    (_, others) => case l3r61PullUnload keyEq independent closing others complementRun actualRan of
      (closed ** image ** (pulled, remaining, related)) =>
        case justInjective (trans (sym isolatedRan) pulled) of
          Refl => case l3r61RunTransport keyEq (symmetric (EffectStateEquivalence keyEq) recoveredOrigin) remaining of
            (out ** (replayed, frame)) =>
              (out ** (replayed, transitive (EffectStateEquivalence keyEq) frame related))
