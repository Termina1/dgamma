module DGamma.L2R65FinishOwner

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.CP4DeletionChildlessInvariant
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R24SingletonFinish
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65ActiveProviderChosen
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished

%default total
%unbound_implicits off

||| Produce Finish after the new child's native registration, not an
||| empty-program Finish. The actual dependency payload runs the witnessed
||| callback and its pushed inverse is installed in the reached row.
export
0 finishOwner : {opened : SystemState Nat Bool (\_ => Unit) Unit String} -> (birth : ChildBirth opened) ->
  (0 actual : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (registry opened) = Just
      (setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView)))) ->
  (provider : Fiber Nat Bool (\_ => Unit) Unit String) ->
  (0 providerAtOpen : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (registry opened) = Just provider) ->
  (0 active : isActive (fiberLifecycle provider) = True) ->
  (0 installed : lookupBinding @{snd fixtureDictionaries} False (ownedValues (fiberTable provider)) = Just ()) ->
  OwnerFinished birth
finishOwner {opened} birth actual provider providerAtOpen active installed =
  MkOwnerFinished reached checked committed payload
    (lookupReplacedFiber @{fst fixtureDictionaries} 6 openedRow payload (registry (childBorn birth)) found)
    Refl (trans (foreignRow 7 sevenSix) (childFound birth))
    (hasChildReplaceFalse (fst fixtureDictionaries) 7 6 payload openedRow (registry (childBorn birth)) found Refl
      (childHasNoChildren birth))
    (trans (foreignRow 5 fiveSix) (childKeepsProvider birth))
  where
    0 sevenSix : Not (the Nat 7 = 6)
    sevenSix Refl impossible

    0 fiveSix : Not (the Nat 5 = 6)
    fiveSix Refl impossible

    openedRow : Fiber Nat Bool (\_ => Unit) Unit String
    openedRow = setFiberLifecycle (freshFiber yieldingOwner Root) (Reloading (componentProgram yieldingOwner) id (ProviderView 5 EmptyView))

    0 found : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 6 (registry (childBorn birth)) = Just openedRow
    found = trans (childKeepsOwner birth) actual

    0 providerFound : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 5 (registry (childBorn birth)) = Just provider
    providerFound = trans (childKeepsProvider birth) providerAtOpen

    0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (childBorn birth) = True
    valid = checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 7 (ChildOf 6) (anchorComponent True)) opened (childBorn birth) OInsertTag (childInserted birth)

    0 selected : providerOf {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} @{snd fixtureDictionaries} False (registry (childBorn birth)) = Just 5
    selected = activeProviderChosen (fst fixtureDictionaries) (snd fixtureDictionaries) 5 False
      (childBorn birth) provider () valid providerFound active installed

    0 loaded : valueFromProvider {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} @{snd fixtureDictionaries} 5 False (registry (childBorn birth)) = Just ()
    loaded = rewrite providerFound in installed

    0 committed : resolveCommittedValues {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} @{snd fixtureDictionaries} [False] (ProviderView 5 EmptyView) (registry (childBorn birth)) =
      Just (OneDepValue () NoDepValues)
    committed = rewrite loaded in Refl

    0 matches : targetMatches @{fst fixtureDictionaries}
      (targetFiber @{fst fixtureDictionaries} @{snd fixtureDictionaries} openedRow (registry (childBorn birth)))
      (ProviderView 5 EmptyView) = True
    matches = rewrite selected in Refl

    local : LocalState Bool (\_ => Unit) Unit (componentProvisions yieldingOwner)
    local = MkLocalState (worldState (childBorn birth))
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions yieldingOwner) (ownedValues (fiberTable openedRow)))

    payload : Fiber Nat Bool (\_ => Unit) Unit String
    payload = finishPayloadAfterEffect (snd fixtureDictionaries) openedRow id (ProviderView 5 EmptyView) local id

    reached : SystemState Nat Bool (\_ => Unit) Unit String
    reached = MkSystemState (localWorld local) (replaceBinding @{fst fixtureDictionaries} 6 payload (registry (childBorn birth)))

    0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      (LAdvance 6) (childBorn birth) = Just (LFinishTag, reached)
    checked = checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) (childBorn birth) reached LFinishTag valid
      (singletonFinishRaw (fst fixtureDictionaries) (snd fixtureDictionaries) 6 (childBorn birth) openedRow
        (head (componentProgram yieldingOwner)) id (ProviderView 5 EmptyView) (OneDepValue () NoDepValues)
        local id found Refl committed Refl matches)

    0 foreignRow : (other : Nat) -> (0 apart : Not (other = 6)) ->
      lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} other (registry reached) = lookupFiber @{fst fixtureDictionaries} other (registry (childBorn birth))
    foreignRow other apart = lookupReplaceOther @{fst fixtureDictionaries} other 6 apart payload (registry (childBorn birth))
