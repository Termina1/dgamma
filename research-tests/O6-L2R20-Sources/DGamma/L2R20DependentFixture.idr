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

||| A valid active provider with a nonempty owned table is the starting
||| environment. OInsert2 installs the real consumer; OInsert5 then installs
||| a distinct inactive root that declares False, not the consumed key True.
public export
0 dependentFixtureSources : DependentFixtureSources
dependentFixtureSources = MkDependentFixtureSources original withSubject withOther Refl Refl Refl Refl Refl Refl
  where
    provider : Fiber Nat Bool (\key => Unit) Unit String
    provider = MkFiber (smallComponent True) Root False
      (MkOwnedTable (insertBinding @{snd fixtureDictionaries} True () emptyContext Refl) (\key, present => present))
      (Active id EmptyView)
    original : SystemState Nat Bool (\key => Unit) Unit String
    original = MkSystemState () (insertBinding @{fst fixtureDictionaries} 0 provider emptyContext Refl)
    withSubject : SystemState Nat Bool (\key => Unit) Unit String
    withSubject = MkSystemState () (insertBinding @{fst fixtureDictionaries} 2
      (freshFiber (MkComponent trueDependency (MkCoeffectSpec [] UniqueNil) []) Root) (registry original) Refl)
    withOther : SystemState Nat Bool (\key => Unit) Unit String
    withOther = MkSystemState () (insertBinding @{fst fixtureDictionaries} 5
      (freshFiber (anchorComponent False) Root) (registry withSubject) Refl)

||| Produce all four checked lifecycle shapes from the actual source and
||| inserted root. No Begin/Finish successor, lookup or guard is prefilled.
export
0 nonemptyViewPair : DependentLifecycleInsertPair Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 5 2 Root Root (anchorComponent False)
  trueDependency (MkCoeffectSpec [] UniqueNil) (ProviderView 0 EmptyView)
  (subjectSource dependentFixtureSources) (foreignSource dependentFixtureSources)
nonemptyViewPair = loadViewAcrossCheckedInsert (fst fixtureDictionaries) (snd fixtureDictionaries)
  5 2 Root Root (anchorComponent False) trueDependency (MkCoeffectSpec [] UniqueNil) (ProviderView 0 EmptyView)
  (subjectSource dependentFixtureSources) (foreignSource dependentFixtureSources)
  (checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 2 Root (MkComponent trueDependency (MkCoeffectSpec [] UniqueNil) []))
    (providerOnly dependentFixtureSources) (subjectSource dependentFixtureSources) OInsertTag
    (subjectRegistrationChecked dependentFixtureSources))
  distinctActor (subjectLookup dependentFixtureSources) (subjectResolvedView dependentFixtureSources)
  (foreignRegistrationChecked dependentFixtureSources)
  where
    0 distinctActor : Not (the Nat 2 = 5)
    distinctActor Refl impossible

||| Both sides are actually reached from the same provider environment.
||| The new side has the additional checked OInsert5 before Begin/Finish.
export
0 reachedNonemptyViewRuns :
  (Transitions (providerOnly dependentFixtureSources) (shapeTarget (finishedShape (oldViewLeg nonemptyViewPair))),
   Transitions (providerOnly dependentFixtureSources) (shapeTarget (finishedShape (newViewLeg nonemptyViewPair))))
reachedNonemptyViewRuns =
  (MoreTransitions consumer (lifeTail (oldViewLeg nonemptyViewPair)),
   MoreTransitions consumer (MoreTransitions foreignStep (lifeTail (newViewLeg nonemptyViewPair))))
  where
    0 consumer : Transition (providerOnly dependentFixtureSources) (subjectSource dependentFixtureSources)
    consumer = Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 2 Root (MkComponent trueDependency (MkCoeffectSpec [] UniqueNil) [])) OInsertTag
      (subjectRegistrationChecked dependentFixtureSources)
    0 foreignStep : Transition (subjectSource dependentFixtureSources) (foreignSource dependentFixtureSources)
    foreignStep = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag
      (authenticForeignInsert nonemptyViewPair)
    0 lifeTail : {source : SystemState Nat Bool (\key => Unit) Unit String} ->
      (leg : EmptyViewLeg Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 2 Root
        trueDependency (MkCoeffectSpec [] UniqueNil) (ProviderView 0 EmptyView) source) ->
      Transitions source (shapeTarget (finishedShape leg))
    lifeTail leg = MoreTransitions
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (shapeChecked (begunShape leg)))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag
        (shapeChecked (finishedShape leg))) NoTransitions)

||| Observe the actual dependent payload, the Unit stored under True, and
||| the exact installed foreign fiber after the new native Finish.
export
0 reachedNonemptyViewObservations :
  (resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries} {value = \key => Unit}
    {world = Unit} {error = String} (dependencies trueDependency) (ProviderView 0 EmptyView)
    (registry (foreignSource dependentFixtureSources)) = Just (OneDepValue () NoDepValues),
   lookupFiber @{fst fixtureDictionaries} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} 2
    (registry (shapeTarget (finishedShape (newViewLeg nonemptyViewPair)))) =
   lookupFiber @{fst fixtureDictionaries} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} 2
    (registry (shapeTarget (finishedShape (oldViewLeg nonemptyViewPair)))),
   lookupFiber @{fst fixtureDictionaries} {key = Bool} {value = \key => Unit} {world = Unit} {error = String} 5
    (registry (shapeTarget (finishedShape (newViewLeg nonemptyViewPair)))) = Just (freshFiber (anchorComponent False) Root))
reachedNonemptyViewObservations =
  (trans (committedValuesAgree nonemptyViewPair) (subjectResolvedValues dependentFixtureSources),
   trans (finishedViewInstalled (newViewLeg nonemptyViewPair)) (sym (finishedViewInstalled (oldViewLeg nonemptyViewPair))),
   trans (foreignLookupAfterLoad nonemptyViewPair) Refl)
