module DGamma.L2R20DependentFixture

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import Prelude.EqOrd
import Prelude.Num
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R16AnchorStates
import DGamma.L2R20DependentLifecycle
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| The subject uses one real dependency (True), unlike the earlier quiet
||| fixture. The observable provider table contains that actual key.
public export
trueDependency : CoeffectSpec Bool
trueDependency = MkCoeffectSpec [True] (UniqueCons (\none => uninhabited none) UniqueNil)
