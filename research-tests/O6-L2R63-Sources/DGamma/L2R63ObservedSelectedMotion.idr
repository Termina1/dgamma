module DGamma.L2R63ObservedSelectedMotion

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserveEffect
import DGamma.L2R63ObserverEffectReadback
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverTapes
import DGamma.L2R63ObserverRootSites
import DGamma.L2R63ObserverNotAttached
import DGamma.L2R63SelectedRootPairMotion
import DGamma.L2R63ObserverSelectedMotion

%default total
%unbound_implicits off

||| Close the restricted motion on the literally observed R21-derived
||| callback result, not an arbitrary supplied result or one computed on
||| an independently hypothesized local input.
export
0 observedSelectedMotion : (lifePriority : Nat -> Nat -> Bool) ->
  (ran : ObserverEffectRun **
    (ran = observeEffect,
     SelectedRootPairMotion (fst fixtureDictionaries) (snd fixtureDictionaries) lifePriority
       (fst (observerTapes ran)) (snd (observerTapes ran)) 2 5 (programLeaf Nothing)
       (fst (observerRootSites ran)) (snd (observerRootSites ran)),
     localWorld (resultLocal ran) = True,
     localWorld (resultUndo ran (normalizeLocal @{snd fixtureDictionaries}
       (componentProvisions noRegistrationObserver) (resultLocal ran))) = False,
     Not (AttachedBundleOccurrence Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
       (snd (observerTapes ran)) (OInsert 5 Root (programLeaf Nothing)) (locatedActionOrdinal (snd (observerRootSites ran))))))
observedSelectedMotion lifePriority = seal observeEffect Refl
  where
    0 seal : (ran : ObserverEffectRun) -> (0 exact : ran = observeEffect) ->
      (run : ObserverEffectRun **
        (run = observeEffect,
         SelectedRootPairMotion (fst fixtureDictionaries) (snd fixtureDictionaries) lifePriority
           (fst (observerTapes run)) (snd (observerTapes run)) 2 5 (programLeaf Nothing)
           (fst (observerRootSites run)) (snd (observerRootSites run)),
         localWorld (resultLocal run) = True,
         localWorld (resultUndo run (normalizeLocal @{snd fixtureDictionaries}
           (componentProvisions noRegistrationObserver) (resultLocal run))) = False,
         Not (AttachedBundleOccurrence Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
           (snd (observerTapes run)) (OInsert 5 Root (programLeaf Nothing)) (locatedActionOrdinal (snd (observerRootSites run))))))
    seal ran exact = case observerEffectReadback ran of
      (_, changed, restored) => (ran ** (exact, observerSelectedMotion lifePriority ran, changed, restored,
        snd (observerNotAttached ran (OInsert 5 Root (programLeaf Nothing)) (locatedActionOrdinal (snd (observerRootSites ran))))))
