module DGamma.L2R63ObserverEffectRun

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut

%default total
%unbound_implicits off

||| The one callback result at the actual already-open local input.
||| The dependency is Bool-valued; the result includes the returned undo,
||| not an equality to a separately manufactured inverse.
public export
record ObserverEffectRun where
  constructor MkObserverEffectRun
  actualCaps : DepValues Bool ProgramValue [True]
  resultLocal : LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver)
  resultUndo : LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver) ->
    LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver)
  0 capsObserved : resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    {value = ProgramValue} {world = Bool} {error = String} [True] (ProviderView 0 EmptyView)
    (registry (observerCut True False)) = Just actualCaps
  0 callbackObserved : runStepEffect (head (componentProgram noRegistrationObserver)) actualCaps
    (MkLocalState (worldState (observerCut True False))
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions noRegistrationObserver)
        (ownedValues (fiberTable (singletonOpened noRegistrationObserver {name = Nat} Root (ProviderView 0 EmptyView)))))) =
    Right (resultLocal, resultUndo)
