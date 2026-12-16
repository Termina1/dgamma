module DGamma.L2R63NoRegistrationObserver

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram

%default total
%unbound_implicits off

||| Use the R21 dependency-sensitive callback and its recovery witness,
||| without its registration request. This is a new restricted component,
||| not a claim that the original R21 host has no registration yield.
public export
noRegistrationObserver : Component Bool ProgramValue Bool String
noRegistrationObserver = MkComponent trueDependency (MkCoeffectSpec [] UniqueNil)
  [MkStepEffect Nothing (runStepEffect original) (stepWitness original)]
  where
    original : StepEffect Bool ProgramValue Bool String [True] (MkCoeffectSpec [] UniqueNil)
    original = head (componentProgram observingComponent)
