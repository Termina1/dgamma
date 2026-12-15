module DGamma.L2R65YieldingOwner

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R64FalseObserver

%default total
%unbound_implicits off

||| Fresh owner6 uses the witnessed False-dependent callback, now with an
||| explicit native registration tag 9. It has no provisions of its own.
public export
yieldingOwner : Component Bool (\_ => Unit) Unit String
yieldingOwner = MkComponent (componentDependencies falseObserver) (componentProvisions falseObserver)
  [MkStepEffect (Just 9) (runStepEffect original) (stepWitness original)]
  where
    original : StepEffect Bool (\_ => Unit) Unit String [False] (MkCoeffectSpec [] UniqueNil)
    original = head (componentProgram falseObserver)
