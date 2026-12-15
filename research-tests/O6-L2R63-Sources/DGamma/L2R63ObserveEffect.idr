module DGamma.L2R63ObserveEffect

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

||| Observe committed capability and then the successful callback once
||| at the actual local input. Both R24 finishes will share this result.
export
0 observeEffect : ObserverEffectRun
observeEffect = readCaps observedCaps Refl
  where
    input : LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver)
    input = MkLocalState (worldState (observerCut True False))
      (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions noRegistrationObserver)
        (ownedValues (fiberTable (singletonOpened noRegistrationObserver {name = Nat} Root (ProviderView 0 EmptyView)))))

    observedCaps : Maybe (DepValues Bool ProgramValue [True])
    observedCaps = resolveCommittedValues @{fst fixtureDictionaries} @{snd fixtureDictionaries}
      {value = ProgramValue} {world = Bool} {error = String} [True] (ProviderView 0 EmptyView) (registry (observerCut True False))

    runAtInput : DepValues Bool ProgramValue [True] -> Either String
      (LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver),
       LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver) ->
       LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver))
    runAtInput caps = runStepEffect (head (componentProgram noRegistrationObserver)) caps input

    succeeded : {0 e, a : Type} -> Either e a -> Bool
    succeeded (Left _) = False
    succeeded (Right _) = True

    0 readResult : (caps : DepValues Bool ProgramValue [True]) -> (0 read : observedCaps = Just caps) ->
      (result : Either String (LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver),
       LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver) ->
       LocalState Bool ProgramValue Bool (componentProvisions noRegistrationObserver))) ->
      (0 ran : runAtInput caps = result) -> ObserverEffectRun
    readResult caps read (Right (after, undo)) ran = MkObserverEffectRun caps after undo read ran
    readResult caps read (Left err) ran = absurd (uninhabited (trans (sym positive) (cong succeeded ran)))
      where
        0 positive : succeeded (runAtInput caps) = True
        positive = replace {p = \v => succeeded (runAtInput v) = True}
          (justInjective (trans known read)) Refl
          where
            0 known : Just (OneDepValue {key = Bool} {value = ProgramValue} True NoDepValues) = observedCaps
            known = Refl

    0 readCaps : (seen : Maybe (DepValues Bool ProgramValue [True])) -> (0 read : observedCaps = seen) -> ObserverEffectRun
    readCaps (Just caps) read = readResult caps read (runAtInput caps) Refl
    readCaps Nothing read = absurd (nothingIsNotJust (sym (trans known read)))
      where
        0 known : Just (OneDepValue {key = Bool} {value = ProgramValue} True NoDepValues) = observedCaps
        known = Refl
