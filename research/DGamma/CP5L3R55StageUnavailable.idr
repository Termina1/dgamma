module DGamma.CP5L3R55StageUnavailable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a missing capability produces Nothing. Both callback branches
||| produce a defined observation, including a raised error.
public export
0 l3r55StageUnavailable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (component : Component key value world error) ->
  (view : View name (dependencies (componentDependencies component))) ->
  (step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
  (rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))) ->
  (state : EffectState name key value world) ->
  ( (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state = Nothing ->
      iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest state = Nothing),
    (iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest state = Nothing ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state = Nothing) )
l3r55StageUnavailable {key} {value} {world} {error} nameEq keyEq actor component view step rest state =
  (\missing => rewrite missing in Refl,
   inspect (resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state) Refl)
  where
    0 inspect : (seen : Maybe (DepValues key value (dependencies (componentDependencies component)))) ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state = seen ->
      iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest state = Nothing ->
      resolveEffectValues @{keyEq} (dependencies (componentDependencies component)) view state = Nothing
    inspect Nothing exact _ = exact
    inspect (Just capability) exact missing =
      void (callback (runStepEffect step capability (MkLocalState (effectAmbient state)
        (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (effectTables state actor)))) Refl)
      where
        0 callback : (seen : Either error
          (LocalState key value world (componentProvisions component),
           LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))) ->
          runStepEffect step capability (MkLocalState (effectAmbient state)
            (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (effectTables state actor))) = seen -> Void
        callback (Left failure) ran = case trans (sym (defined failure ran)) missing of Refl impossible
          where
            0 defined : (failure : error) ->
              runStepEffect step capability (MkLocalState (effectAmbient state)
                (restrictOwnedPreservingOrder @{keyEq} (componentProvisions component) (effectTables state actor))) = Left failure ->
              iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest state = Just (IteratorRaised failure)
            defined failure ran = rewrite exact in rewrite ran in Refl
        callback (Right (afterStep, undo)) ran = case trans (sym defined) missing of Refl impossible
          where
            0 defined : iteratorStageOutcomeComponentData nameEq keyEq actor component view step rest state =
              Just (IteratorYielded
                (setEffectTable @{nameEq} actor (ownedValues (localTable afterStep)) (setEffectAmbient (localWorld afterStep) state))
                (yieldedInverseEffectMap nameEq keyEq actor (componentProvisions component) undo)
                (MkIteratorContinuation rest))
            defined = rewrite exact in rewrite ran in Refl
