module DGamma.L2R64FalseObserver

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| A singleton no-registration host. Its callback requires the committed
||| False capability even though the fixture's dependent value is Unit.
||| It declares no provision and cannot itself hold the released True key.
public export
falseObserver : Component Bool (\_ => Unit) Unit String
falseObserver = MkComponent
  (MkCoeffectSpec [False] (UniqueCons (\none => uninhabited none) UniqueNil))
  (MkCoeffectSpec [] UniqueNil) [MkStepEffect Nothing run witnessed]
  where
    run : DepValues Bool (\_ => Unit) [False] ->
      LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
      Either String
        (LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil),
         LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
         LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil))
    run (OneDepValue () NoDepValues) before = Right (before, id)

    0 witnessed : {auto keyEq : DecEq Bool} ->
      (caps : DepValues Bool (\_ => Unit) [False]) ->
      (before, after : LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
              LocalState Bool (\_ => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      run caps before = Right (after, undo) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witnessed (OneDepValue () NoDepValues) before _ _ Refl canonical = canonical
