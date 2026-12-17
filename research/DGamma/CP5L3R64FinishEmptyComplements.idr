module DGamma.CP5L3R64FinishEmptyComplements

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R64GroupedOriginal
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Terminal branch only: if both literal complements are empty, the
||| compared cut is already the image on each defined run. The two unary
||| bridges then give exact ambient and ordered rows at the originals.
public export
0 l3r64FinishEmptyComplements :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  (raw : NameBijection name) -> {actor : name} -> {sourceL, sourceR : EffectState name key value world} ->
  (left : L3R64GroupedOriginal nameEq keyEq tapeL actor sourceL) ->
  (right : L3R64GroupedOriginal nameEq keyEq tapeR (renameForward raw actor) sourceR) ->
  L3R64MappedProjectedCut raw (groupCut left) (groupCut right) ->
  (0 emptyL : groupRemaining left = []) -> (0 emptyR : groupRemaining right = []) ->
  L3R64MappedProjectedCut raw (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
l3r64FinishEmptyComplements {name} {key} {world} {error} {value} {nameEq} {endL} {endR} {tapeL} {tapeR} raw left right cut emptyL emptyR =
  comparison (replace {p = \reached => L3R64MappedProjectedCut raw reached (groupImage right)}
    (emptyRun (replace {p = \word => L3R61Run tapeL word (groupCut left) (groupImage left)} emptyL (groupRemainingRun left)))
    (replace {p = L3R64MappedProjectedCut raw (groupCut left)}
      (emptyRun (replace {p = \word => L3R61Run tapeR word (groupCut right) (groupImage right)} emptyR (groupRemainingRun right))) cut))
  where
    0 emptyRun : {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
      {source, image : EffectState name key value world} -> L3R61Run whole [] source image -> source = image
    emptyRun L3R61Nil = Refl

    0 comparison : L3R64MappedProjectedCut raw (groupImage left) (groupImage right) ->
      L3R64MappedProjectedCut raw (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
    comparison related = MkL3R64MappedProjectedCut
      (trans (sym (ambientExact (groupPhysicalBridge left))) (trans (cutAmbient related) (ambientExact (groupPhysicalBridge right))))
      (\watcher => trans (sym (tablesExact (groupPhysicalBridge left) watcher))
        (trans (cutRows related watcher) (tablesExact (groupPhysicalBridge right) (renameForward raw watcher))))
