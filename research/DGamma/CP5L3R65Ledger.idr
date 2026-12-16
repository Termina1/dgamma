module DGamma.CP5L3R65Ledger

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import Data.List.Elem

%default total
%unbound_implicits off

||| At each left name, arbitrary certified selections of the two literal
||| residuals are either both empty or both the complete stable selections
||| in their original retained words. Residual members still trace to those
||| words, so original quiet-endpoint readback is available on either side.
public export
record L3R65Ledger
  {name, key, world, error : Type} {value : key -> Type}
  {initial, endL, endR : SystemState name key value world error}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  (raw : NameBijection name)
  (originalL : List (L3R61Forward tapeL)) (originalR : List (L3R61Forward tapeR))
  (residualL : List (L3R61Forward tapeL)) (residualR : List (L3R61Forward tapeR)) where
  constructor MkL3R65Ledger
  0 residualMemberL : {letter : L3R61Forward tapeL} -> Elem letter residualL -> Elem letter originalL
  0 residualMemberR : {letter : L3R61Forward tapeR} -> Elem letter residualR -> Elem letter originalR
  0 residualSelections : (actor : name) ->
    {selectedL, othersL : List (L3R61Forward tapeL)} -> {selectedR, othersR : List (L3R61Forward tapeR)} ->
    L3R61Partition actor residualL selectedL othersL ->
    L3R61Partition (renameForward raw actor) residualR selectedR othersR ->
    Either (selectedL = [], selectedR = [])
      (originalOthersL : List (L3R61Forward tapeL) ** originalOthersR : List (L3R61Forward tapeR) **
        (L3R61Partition actor originalL selectedL originalOthersL,
         L3R61Partition (renameForward raw actor) originalR selectedR originalOthersR))
