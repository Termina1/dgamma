module DGamma.L2R63ObserverTapeTotal

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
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
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverOwnerReadback
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverLateRootRead
import DGamma.L2R63ObserverTapes
import DGamma.L2R63KeylessBoundary

%default total
%unbound_implicits off

||| CP3 owner-boundary totality on both exact tapes, not a reconstruction
||| of their words. The seeded provider is not an acting owner here.
export
0 observerTapeTotal : (ran : ObserverEffectRun) ->
  (TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) (fst (observerTapes ran)),
   TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) (snd (observerTapes ran)))
observerTapeTotal ran =
  (TraceComponentsTotalStep birth _ birthTotal
    (TraceComponentsTotalStep (begun False) _ (beginTotal False)
      (TraceComponentsTotalStep (finished False) _ (finishTotal False)
        (TraceComponentsTotalStep late _ lateTotal TraceComponentsTotalEnd))),
   TraceComponentsTotalStep birth _ birthTotal
    (TraceComponentsTotalStep early _ earlyTotal
      (TraceComponentsTotalStep (begun True) _ (beginTotal True)
        (TraceComponentsTotalStep (finished True) _ (finishTotal True) TraceComponentsTotalEnd))))
  where
    ne : DecEq Nat
    ne = fst fixtureDictionaries
    ke : DecEq Bool
    ke = snd fixtureDictionaries

    opened, done : Fiber Nat Bool ProgramValue Bool String
    opened = singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView)
    done = finishPayloadAfterEffect ke opened id (ProviderView 0 EmptyView) (resultLocal ran) (resultUndo ran)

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

    0 birthTotal : TransitionComponentTotal ne ke birth
    birthTotal = keylessBoundary ne ke birth (freshFiber noRegistrationObserver Root) Refl Refl
    0 earlyTotal : TransitionComponentTotal ne ke early
    earlyTotal = keylessBoundary ne ke early (freshFiber (programLeaf Nothing) Root) Refl Refl
    0 lateTotal : TransitionComponentTotal ne ke late
    lateTotal = keylessBoundary ne ke late (freshFiber (programLeaf Nothing) Root) (observerLateRootRead ran) Refl
    0 beginTotal : (side : Bool) -> TransitionComponentTotal ne ke (begun side)
    beginTotal side = case observerOwnerReadback ran side of
      (beginRead, _, _) => keylessBoundary ne ke (begun side) opened beginRead Refl
    0 finishTotal : (side : Bool) -> TransitionComponentTotal ne ke (finished side)
    finishTotal side = case observerOwnerReadback ran side of
      (_, finishRead, declaration) => keylessBoundary ne ke (finished side) done finishRead
        (cong (dependencies . componentProvisions) declaration)
