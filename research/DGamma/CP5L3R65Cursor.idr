module DGamma.CP5L3R65Cursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5L3R65Ledger
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| One reached pair of projected cuts and their literal defined suffixes.
||| The endpoint targets remain the two fixed physical originals.
public export
record L3R65Cursor
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, endL, endR : SystemState name key value world error}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  (raw : NameBijection name)
  (originalL : List (L3R61Forward tapeL)) (originalR : List (L3R61Forward tapeR))
  (remainingL : List (L3R61Forward tapeL)) (remainingR : List (L3R61Forward tapeR)) where
  constructor MkL3R65Cursor
  0 cursorCutL : EffectState name key value world
  0 cursorCutR : EffectState name key value world
  0 cursorImageL : EffectState name key value world
  0 cursorImageR : EffectState name key value world
  0 cursorRunL : L3R61Run tapeL remainingL cursorCutL cursorImageL
  0 cursorRunR : L3R61Run tapeR remainingR cursorCutR cursorImageR
  0 cursorBridgeL : EffectStateRelated keyEq cursorImageL (projectEffectState @{nameEq} endL)
  0 cursorBridgeR : EffectStateRelated keyEq cursorImageR (projectEffectState @{nameEq} endR)
  0 cursorCut : L3R64MappedProjectedCut raw cursorCutL cursorCutR
  0 cursorLedger : L3R65Ledger raw originalL originalR remainingL remainingR
