module DGamma.CP5L3R21DemandStamps

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Demand one candidate for each generation-environment entry whose actual
||| registry cell is generated. This enumerates rows; it does not decide
||| continuity, discard classification, or admissibility across histories.
public export
l3r21DemandStamps :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> GenerationEnvironment name ->
  Registry name key value world error -> List (RegistrationGeneration name)
l3r21DemandStamps nameEq [] fibers = []
l3r21DemandStamps nameEq ((actor, stamp) :: rest) fibers =
  case lookupFiber @{nameEq} actor fibers of
    Nothing => l3r21DemandStamps nameEq rest fibers
    Just fiber => case fiberParent fiber of
      Root => l3r21DemandStamps nameEq rest fibers
      ChildOf _ => stamp :: l3r21DemandStamps nameEq rest fibers
