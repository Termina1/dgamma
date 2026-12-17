module DGamma.R262ReadOpenedCore

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R259ActivationWord
import DGamma.R262CheckActivationBody
import DGamma.R262NativeWord
import DGamma.R262OpenedCore
import Decidable.Equality

%default total
%unbound_implicits off

||| Invert the aligned native opening and give its actual tail to the
||| checked activation judge. No new Begin equation is computed.
public export
0 r262ReadOpenedCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> {core : Transitions first last} ->
  {word : List (Action name key value world error, RuleTag)} ->
  R259ActivationWord owner True word -> R262NativeWord core ((LBegin owner, LBeginTag) :: word) ->
  AlignedTransitions name key world error value nameEq keyEq core -> R262OpenedCore nameEq keyEq owner core
r262ReadOpenedCore nameEq keyEq owner grammar (R262NativeStep _ _ action rule later) aligned =
  case aligned of
    AlignedStep {middle} _ _ checked body bodyAligned =>
      case action of
        Refl => case rule of
          Refl => MkR262OpenedCore middle (MkBeginStep checked) body
            (r262CheckActivationBody nameEq keyEq owner grammar later bodyAligned) bodyAligned Refl
