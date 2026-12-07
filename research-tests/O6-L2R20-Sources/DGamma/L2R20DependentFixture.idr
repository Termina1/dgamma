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

||| Native fixture input: one active provider, actual subject registration,
||| and a checked distinct foreign registration with a different provision.
||| Source lookup and resolved dependent value are individually observable.
public export
record DependentFixtureSources where
  constructor MkDependentFixtureSources
  providerOnly : SystemState Nat Bool (\key => Unit) Unit String
  subjectSource : SystemState Nat Bool (\key => Unit) Unit String
  foreignSource : SystemState Nat Bool (\key => Unit) Unit String
  0 providerSourceValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} providerOnly = True
  0 subjectRegistrationChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 2 Root (MkComponent trueDependency (MkCoeffectSpec [] UniqueNil) [])) providerOnly = Just (OInsertTag, subjectSource)
  0 foreignRegistrationChecked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 5 Root (anchorComponent False)) subjectSource = Just (OInsertTag, foreignSource)
  0 subjectLookup : lookupFiber @{fst fixtureDictionaries} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
    2 (registry subjectSource) = Just (freshFiber (MkComponent trueDependency (MkCoeffectSpec [] UniqueNil) []) Root)
  0 subjectResolvedView : resolveView @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = \key => Unit} {world = Unit} {error = String}
    (dependencies trueDependency) (registry subjectSource) = Just (ProviderView 0 EmptyView)
  0 subjectResolvedValues : resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = \key => Unit}
    {world = Unit} {error = String} (dependencies trueDependency) (ProviderView 0 EmptyView) (registry subjectSource) =
      Just (OneDepValue () NoDepValues)
