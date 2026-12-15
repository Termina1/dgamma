module DGamma.R264InteriorSource

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R263SourceBodyCut
import DGamma.R264CoreCell
import DGamma.R264CoreCut
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Strictly interior Finish retains both pieces of the original core.
||| A consumer can query any actual residual core row, separately from
||| the still-unconsumed ordered bundle.
public export
record R264InteriorSource
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (owner : name)
  {first, boundary, final : SystemState name key value world error}
  {word : List (Action name key value world error, RuleTag)}
  (core : Transitions first boundary) (bundle : Transitions boundary final)
  (cut : R263SourceBodyCut (appendTransitions core bundle) word) where
  constructor MkR264InteriorSource
  innerCoreCut : R264CoreCut nameEq owner core (length word)
  0 beforeBoundary : LT (length word) (transitionCount core)
  0 actualInteriorResidue : the (state : SystemState name key value world error ** Transitions state final)
    (finishState cut ** sourceResidue cut) = (innerState innerCoreCut ** appendTransitions (coreResidue innerCoreCut) bundle)
  0 readResidualCell : {before, next : SystemState name key value world error} ->
    {edge : Transition before next} -> OccursIn edge (coreResidue innerCoreCut) -> R264CoreCell nameEq keyEq owner edge
