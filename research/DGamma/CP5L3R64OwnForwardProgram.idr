module DGamma.CP5L3R64OwnForwardProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramRow
import DGamma.CP5L3R64ProgramWord
import DGamma.CP5L3R64SnocMatched
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

||| The literal successful head extends its owner's consumed program only
||| on the native matched arms. A landing actually reaches Unloading and
||| carries no claim of successful completion of the declared program.
public export
0 l3r64OwnForwardProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (label : L3R61Forward whole) -> {selected : List (L3R61Forward whole)} ->
  l3r64ProgramRow (forwardNameEq label) (forwardKeyEq label) (forwardActor label) selected
    (lookupFiber @{forwardNameEq label} (forwardActor label) (registry (actionBeforeState (forwardOccurrence label)))) ->
  l3r64ProgramRow (forwardNameEq label) (forwardKeyEq label) (forwardActor label) (selected ++ [label])
    (lookupFiber @{forwardNameEq label} (forwardActor label) (registry (actionAfterState (forwardOccurrence label))))
l3r64OwnForwardProgram {whole}
    (MkL3R61Forward nameEq keyEq actor component view step rest located undo (L3R61Matched _ _ _ _ _ _ _ _ _ native) stamp)
    {selected} prior =
  case nativeDestination native of
    Left (empty, _, found) => replace {p = l3r64ProgramRow nameEq keyEq actor {whole} (selected ++ [
          MkL3R61Forward nameEq keyEq actor component view step rest located undo
            (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp])} (sym found)
      (replace {p = \suffix => L3R64ProgramWord nameEq keyEq actor {whole} component (componentProgram component) suffix
          (selected ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo
            (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp])} empty
        (l3r64SnocMatched located native stamp
          (replace {p = l3r64ProgramRow nameEq keyEq actor {whole} selected} (nativeSource native) prior)))
    Right (_ ** _ ** (_, _, found)) => replace {p = l3r64ProgramRow nameEq keyEq actor {whole} (selected ++ [
          MkL3R61Forward nameEq keyEq actor component view step rest located undo
            (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp])} (sym found)
      (l3r64SnocMatched located native stamp
        (replace {p = l3r64ProgramRow nameEq keyEq actor {whole} selected} (nativeSource native) prior))
l3r64OwnForwardProgram {whole}
    (MkL3R61Forward nameEq keyEq actor component view step rest located undo (L3R61Landing _ _ _ _ _ _ _ _ _ native edge) stamp)
    {selected} _ = replace {p = l3r64ProgramRow nameEq keyEq actor {whole} (selected ++ [
      MkL3R61Forward nameEq keyEq actor component view step rest located undo
        (L3R61Landing nameEq keyEq actor located component view step rest undo native edge) stamp])} (sym (landingDestination native)) ()
