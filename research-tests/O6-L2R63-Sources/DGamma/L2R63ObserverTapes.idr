module DGamma.L2R63ObserverTapes

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBirth
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape

%default total
%unbound_implicits off

||| Executions of birth/Begin/Finish/foreign and birth/foreign/Begin/Finish,
||| with all transitions on the already certified physical cuts. Both use
||| the exact same observation passed to the R24 producer.
public export
0 observerTapes : (ran : ObserverEffectRun) ->
  (Transitions (programState False 0) (shapeTarget (observerLateShape ran)),
   Transitions (programState False 0) (shapeTarget (observerPhysicalFinish ran True)))
observerTapes ran = (MoreTransitions birth (MoreTransitions (begun False)
  (MoreTransitions (finished False) (MoreTransitions late NoTransitions))),
  MoreTransitions birth (MoreTransitions early (MoreTransitions (begun True) (MoreTransitions (finished True) NoTransitions))))
  where
    0 birth : Transition (programState False 0) (observerCut False False)
    birth = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 2 Root noRegistrationObserver) OInsertTag observerBirth
    0 begun : (side : Bool) -> Transition (observerCut False side) (shapeTarget (observerBeginShape side))
    begun side = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 2) LBeginTag (shapeChecked (observerBeginShape side))
    0 finished : (side : Bool) -> Transition (shapeTarget (observerBeginShape side)) (shapeTarget (observerPhysicalFinish ran side))
    finished side = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag
      (shapeChecked (observerPhysicalFinish ran side))
    0 early : Transition (observerCut False False) (observerCut False True)
    early = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (observerInsert False)
    0 late : Transition (shapeTarget (observerPhysicalFinish ran False)) (shapeTarget (observerLateShape ran))
    late = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (shapeChecked (observerLateShape ran))
