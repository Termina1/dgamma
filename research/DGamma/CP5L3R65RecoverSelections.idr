module DGamma.CP5L3R65RecoverSelections

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R65Ledger

%default total
%unbound_implicits off

||| One nonempty side rules out the ledger's both-empty arm. The two
||| original partitions keep exactly the respective residual selections.
public export
0 l3r65RecoverSelections :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {raw : NameBijection name} -> (actor : name) ->
  {originalL, residualL, selectedL, othersL : List (L3R61Forward tapeL)} ->
  {originalR, residualR, selectedR, othersR : List (L3R61Forward tapeR)} ->
  L3R65Ledger raw originalL originalR residualL residualR ->
  L3R61Partition actor residualL selectedL othersL ->
  L3R61Partition (renameForward raw actor) residualR selectedR othersR ->
  Either (Not (selectedL = [])) (Not (selectedR = [])) ->
  (priorL : List (L3R61Forward tapeL) ** priorR : List (L3R61Forward tapeR) **
    (L3R61Partition actor originalL selectedL priorL,
     L3R61Partition (renameForward raw actor) originalR selectedR priorR))
l3r65RecoverSelections actor ledger partL partR nonempty = case residualSelections ledger actor partL partR of
  Left (emptyL, emptyR) => case nonempty of
    Left leftNonempty => void (leftNonempty emptyL)
    Right rightNonempty => void (rightNonempty emptyR)
  Right original => original
