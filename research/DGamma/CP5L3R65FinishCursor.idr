module DGamma.CP5L3R65FinishCursor

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65Cursor
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both empty runs are identities. Compose the compared cuts with each
||| side's own bridge to its original physical endpoint.
public export
0 l3r65FinishCursor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (raw : NameBijection name) ->
  {originalL : List (L3R61Forward tapeL)} -> {originalR : List (L3R61Forward tapeR)} ->
  L3R65Cursor nameEq keyEq raw originalL originalR [] [] ->
  L3R64MappedProjectedCut raw (projectEffectState @{nameEq} endL) (projectEffectState @{nameEq} endR)
l3r65FinishCursor raw (MkL3R65Cursor _ _ _ _ L3R61Nil L3R61Nil bridgeL bridgeR cut _) =
  MkL3R64MappedProjectedCut
    (trans (sym (ambientExact bridgeL)) (trans (cutAmbient cut) (ambientExact bridgeR)))
    (\actor => trans (sym (tablesExact bridgeL actor)) (trans (cutRows cut actor) (tablesExact bridgeR (renameForward raw actor))))
