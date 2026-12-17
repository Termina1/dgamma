module DGamma.CP5L3R65InitialLedger

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R65Ledger
import Data.List.Elem

%default total
%unbound_implicits off

||| Initially each certified residual selection is its own original one.
public export
0 l3r65InitialLedger :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  (raw : NameBijection name) ->
  {originalL : List (L3R61Forward tapeL)} -> {originalR : List (L3R61Forward tapeR)} ->
  L3R65Ledger raw originalL originalR originalL originalR
l3r65InitialLedger {name} {tapeL} {tapeR} raw {originalL} {originalR} = MkL3R65Ledger id id original
  where
    0 original : (actor : name) ->
      {selectedL, othersL : List (L3R61Forward tapeL)} -> {selectedR, othersR : List (L3R61Forward tapeR)} ->
      L3R61Partition actor originalL selectedL othersL ->
      L3R61Partition (renameForward raw actor) originalR selectedR othersR ->
      Either (selectedL = [], selectedR = [])
        (keepL : List (L3R61Forward tapeL) ** keepR : List (L3R61Forward tapeR) **
          (L3R61Partition actor originalL selectedL keepL,
           L3R61Partition (renameForward raw actor) originalR selectedR keepR))
    original _ {othersL} {othersR} partL partR = Right (othersL ** othersR ** (partL, partR))
