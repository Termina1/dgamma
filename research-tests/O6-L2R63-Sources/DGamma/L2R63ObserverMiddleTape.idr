module DGamma.L2R63ObserverMiddleTape

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBirth
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverR24Finish

%default total
%unbound_implicits off

||| Genuine intermediate tape: Birth / Begin / Insert / Finish. This is
||| the R24 already-open observation itself, not just an arithmetic word
||| inserted between the two certified extreme executions.
public export
0 observerMiddleTape : (ran : ObserverEffectRun) ->
  Transitions (programState False 0) (shapeTarget (finishAfterInsert (observerR24Finish ran)))
observerMiddleTape ran = MoreTransitions
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 2 Root noRegistrationObserver) OInsertTag observerBirth)
  (MoreTransitions
    (Fired {afterState = observerCut True False} (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LBegin 2) LBeginTag (shapeChecked (observerBeginShape False)))
    (MoreTransitions
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (programLeaf Nothing)) OInsertTag (observerInsert True))
      (MoreTransitions
        (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 2) LFinishTag
          (shapeChecked (finishAfterInsert (observerR24Finish ran)))) NoTransitions)))
