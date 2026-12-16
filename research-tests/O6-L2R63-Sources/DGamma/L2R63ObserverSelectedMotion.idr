module DGamma.L2R63ObserverSelectedMotion

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R23ChainWord
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBirth
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverR24Finish
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverTapes
import DGamma.L2R63ObserverMiddleTape
import DGamma.L2R63ObserverRootSites
import DGamma.L2R63ObserverTapeTotal
import DGamma.L2R63ObserverEndpoint
import DGamma.L2R63ObserverEarliestPlacement
import DGamma.L2R63ObserverOrderDescent
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63ScheduleLexLess
import DGamma.L2R63NativeScheduleRank
import DGamma.L2R63SelectedRootPairMotion

%default total
%unbound_implicits off

||| Close the restricted operational motion over the exact reached pair.
||| The old source selector identifies the reached early birth, the
||| rank drops only in its secondary component, and both actual tapes
||| retain their CP3 owner-boundary totality and common endpoint snapshot.
export
0 observerSelectedMotion : (lifePriority : Nat -> Nat -> Bool) -> (ran : ObserverEffectRun) ->
  SelectedRootPairMotion (fst fixtureDictionaries) (snd fixtureDictionaries) lifePriority
    (fst (observerTapes ran)) (snd (observerTapes ran)) 2 5 (programLeaf Nothing)
    (fst (observerRootSites ran)) (snd (observerRootSites ran))
observerSelectedMotion lifePriority ran = case observerEarliestPlacement ran of
  (placed, fresh, chosen) => case observerTapeTotal ran of
    (sourceTotal, targetTotal) => case observerOrderDescent lifePriority ran of
      (_, _, decreases) => MkSelectedRootPairMotion {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries} {lifePriority}
        {oldTape = fst (observerTapes ran)} {newTape = snd (observerTapes ran)} {actor = 2} {root = 5} {component = programLeaf Nothing}
        {oldBirth = fst (observerRootSites ran)} {newBirth = snd (observerRootSites ran)}
        [OInsert 2 Root noRegistrationObserver] [] Refl Refl Refl (LTESucc (LTESucc LTEZero))
        chosen placed fresh (observerEndpoint ran) sourceTotal targetTotal decreases
