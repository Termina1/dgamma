module DGamma.R262OpenedCore

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R262ActivationBody
import Decidable.Equality

%default total
%unbound_implicits off

||| A checked opening and its checked activation body physically reconstruct
||| the consumed core. Neither the pending root nor subsequent tape enters it.
public export
record R262OpenedCore
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key) (owner : name)
  {first, last : SystemState name key value world error} (core : Transitions first last) where
  constructor MkR262OpenedCore
  openedAt : SystemState name key value world error
  actualBegin : BeginStep nameEq keyEq owner first openedAt
  actualBody : Transitions openedAt last
  0 checkedBody : R262ActivationBody nameEq keyEq owner actualBody
  0 alignedBody : AlignedTransitions name key world error value nameEq keyEq actualBody
  0 openedCoreExact : MoreTransitions (beginTransition actualBegin) actualBody = core
