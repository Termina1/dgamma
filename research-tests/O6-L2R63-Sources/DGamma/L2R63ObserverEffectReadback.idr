module DGamma.L2R63ObserverEffectReadback

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverEffectRun

%default total
%unbound_implicits off

||| Inspect what the successful new callback really did. The stored
||| inverse recovers the actual input's world by its own witness.
export
0 observerEffectReadback : (ran : ObserverEffectRun) ->
  (actualCaps ran = OneDepValue True NoDepValues,
   localWorld (resultLocal ran) = True,
   localWorld (resultUndo ran (normalizeLocal @{snd fixtureDictionaries}
     (componentProvisions noRegistrationObserver) (resultLocal ran))) = False)
observerEffectReadback ran = (provided, finished, recovered)
  where
    input : LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver)
    input = MkLocalState (worldState (observerCut True False))
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions noRegistrationObserver)
        (ownedValues (fiberTable (singletonOpened noRegistrationObserver {name = Nat} Root (ProviderView 0 EmptyView)))))

    0 provided : actualCaps ran = OneDepValue True NoDepValues
    provided = justInjective (trans (sym (capsObserved ran)) Refl)

    outWorld : Either String (LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver),
      LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver) ->
      LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver)) -> Maybe Bool
    outWorld (Left _) = Nothing
    outWorld (Right (after, _)) = Just (localWorld after)

    0 finished : localWorld (resultLocal ran) = True
    finished = justInjective (trans (sym (cong outWorld (callbackObserved ran)))
      (trans (cong (\caps => outWorld (runStepEffect (head (componentProgram noRegistrationObserver)) caps input)) provided) Refl))

    0 recovered : localWorld (resultUndo ran (normalizeLocal @{snd fixtureDictionaries}
      (componentProvisions noRegistrationObserver) (resultLocal ran))) = False
    recovered = cong localWorld (restrictedStepRecovery @{snd fixtureDictionaries}
      (head (componentProgram noRegistrationObserver)) (actualCaps ran) (worldState (observerCut True False))
      (ownedValues (fiberTable (singletonOpened noRegistrationObserver {name = Nat} Root (ProviderView 0 EmptyView))))
      (resultLocal ran) (resultUndo ran) (callbackObserved ran))
