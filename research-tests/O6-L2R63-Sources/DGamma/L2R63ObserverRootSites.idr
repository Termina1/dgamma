module DGamma.L2R63ObserverRootSites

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
import DGamma.L2R63ObserverBirth
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverTapes

%default total
%unbound_implicits off

||| Physical Root5 sites on both schedules. The checked prefixes, head
||| and suffix are retained and decompose the actual full tapes.
public export
0 observerRootSites : (ran : ObserverEffectRun) ->
  (LocatedActionOccurrence (OInsert 5 Root (programLeaf Nothing)) (fst (observerTapes ran)),
   LocatedActionOccurrence (OInsert 5 Root (programLeaf Nothing)) (snd (observerTapes ran)))
observerRootSites ran =
  (MkLocatedActionOccurrence (shapeTarget (observerPhysicalFinish ran False)) (shapeTarget (observerLateShape ran))
    (MoreTransitions birth (MoreTransitions (begun False) (MoreTransitions (finished False) NoTransitions)))
    late NoTransitions Refl Refl,
   MkLocatedActionOccurrence (observerCut False False) (observerCut False True)
    (MoreTransitions birth NoTransitions) early
    (MoreTransitions (begun True) (MoreTransitions (finished True) NoTransitions)) Refl Refl)
  where
    ne : DecEq Nat
    ne = fst fixtureDictionaries
    ke : DecEq Bool
    ke = snd fixtureDictionaries

    0 birth : Transition (programState False 0) (observerCut False False)
    birth = Fired ne ke (OInsert 2 Root noRegistrationObserver) OInsertTag observerBirth
    0 begun : (side : Bool) -> Transition (observerCut False side) (shapeTarget (observerBeginShape side))
    begun side = Fired ne ke (LBegin 2) LBeginTag (shapeChecked (observerBeginShape side))
    0 finished : (side : Bool) -> Transition (shapeTarget (observerBeginShape side)) (shapeTarget (observerPhysicalFinish ran side))
    finished side = Fired ne ke (LAdvance 2) LFinishTag (shapeChecked (observerPhysicalFinish ran side))
    0 early : Transition (observerCut False False) (observerCut False True)
    early = Fired ne ke (OInsert 5 Root (programLeaf Nothing)) OInsertTag (observerInsert False)
    0 late : Transition (shapeTarget (observerPhysicalFinish ran False)) (shapeTarget (observerLateShape ran))
    late = Fired ne ke (OInsert 5 Root (programLeaf Nothing)) OInsertTag (shapeChecked (observerLateShape ran))
