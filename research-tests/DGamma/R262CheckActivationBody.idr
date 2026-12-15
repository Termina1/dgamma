module DGamma.R262CheckActivationBody

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R259ActivationWord
import DGamma.R262ActivationBody
import DGamma.R262NativeWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Refine every aligned body edge using its exact native action and tag.
||| The Finish case uses the end of the consumed word, not the end of the
||| tape. The checked successor in each case comes from alignment.
public export
0 r262CheckActivationBody : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) ->
  {first, last : SystemState name key value world error} -> {body : Transitions first last} ->
  {word : List (Action name key value world error, RuleTag)} ->
  R259ActivationWord owner True word -> R262NativeWord body word ->
  AlignedTransitions name key world error value nameEq keyEq body -> R262ActivationBody nameEq keyEq owner body
r262CheckActivationBody nameEq keyEq owner R259WordFinish native aligned =
  case native of
    R262NativeStep _ _ action rule later =>
      case aligned of
        AlignedStep _ _ checked _ _ =>
          case later of
            R262NativeEnd => case action of
              Refl => case rule of
                Refl => R262CheckedFinish checked
r262CheckActivationBody nameEq keyEq owner (R259WordIter grammar) native aligned =
  case native of
    R262NativeStep _ _ action rule later =>
      case aligned of
        AlignedStep _ _ checked rest alignedTail =>
          case action of
            Refl => case rule of
              Refl => R262CheckedIter checked rest (r262CheckActivationBody nameEq keyEq owner grammar later alignedTail)
