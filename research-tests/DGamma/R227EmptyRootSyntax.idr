module DGamma.R227EmptyRootSyntax

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R224LegacySyntax
import Data.List
import Data.List.Elem
import Data.Bool
import Decidable.Equality

%default total
%unbound_implicits off

||| Native right identity at the exact dependent cut; not a word equality.
public export
0 emptyRootRightIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> (core : Transitions first end) ->
  appendTransitions core NoTransitions = core
emptyRootRightIdentity NoTransitions = Refl
emptyRootRightIdentity (MoreTransitions step rest) =
  cong (MoreTransitions step) (emptyRootRightIdentity rest)
