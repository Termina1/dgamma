module DGamma.CP5O19WholeRootObstructionSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Only root births enter the projected input word. Root controls, yielded
||| births and lifecycle actions contribute nothing to this projection.
public export
o19RootBirthHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> List name
o19RootBirthHead (OInsert root Root component) = [root]
o19RootBirthHead (OInsert child (ChildOf parent) component) = []
o19RootBirthHead (ORetire owner) = []
o19RootBirthHead (ORemove owner) = []
o19RootBirthHead (LBegin owner) = []
o19RootBirthHead (LAdvance owner) = []
o19RootBirthHead (LDivert owner) = []
o19RootBirthHead (LLeave owner) = []
o19RootBirthHead (LUnload owner) = []

public export
0 o19RootBirthWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List name
o19RootBirthWord NoTransitions = []
o19RootBirthWord (MoreTransitions step rest) =
  o19RootBirthHead (transitionAction step) ++ o19RootBirthWord rest
