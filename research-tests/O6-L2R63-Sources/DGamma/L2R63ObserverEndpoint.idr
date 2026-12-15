module DGamma.L2R63ObserverEndpoint

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ReplaceForeignHead
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape

%default total
%unbound_implicits off

||| Both final runtime snapshots agree, on the reached endpoints. The
||| payload including its undo is the very same returned R24 payload;
||| no equation is asked of independently computed function values.
export
0 observerEndpoint : (ran : ObserverEffectRun) ->
  runtimeSnapshot (shapeTarget (observerLateShape ran)) = runtimeSnapshot (shapeTarget (observerPhysicalFinish ran True))
observerEndpoint ran = trans (shapeSnapshot (observerLateShape ran))
  (trans (cong prepend (shapeSnapshot (observerPhysicalFinish ran False)))
    (trans heads (sym (shapeSnapshot (observerPhysicalFinish ran True)))))
  where
    fresh, done : Fiber Nat Bool ProgramValue Bool String
    fresh = freshFiber (programLeaf Nothing) Root
    done = finishPayloadAfterEffect (snd fixtureDictionaries) (singletonOpened noRegistrationObserver Root (ProviderView 0 EmptyView))
      id (ProviderView 0 EmptyView) (resultLocal ran) (resultUndo ran)

    prepend : RuntimeSnapshot Nat Bool Bool String ProgramValue -> RuntimeSnapshot Nat Bool Bool String ProgramValue
    prepend snap = MkRuntimeSnapshot (snapshotWorld snap) (Bind 5 fresh :: snapshotBindings snap)

    0 apart : Not (the Nat 2 = 5)
    apart Refl impossible

    0 heads : MkRuntimeSnapshot {name = Nat} {key = Bool} {world = Bool} {error = String} {value = ProgramValue} (localWorld (resultLocal ran))
        (Bind 5 fresh :: replaceEntries {value = FiberAt Nat Bool ProgramValue Bool String} @{fst fixtureDictionaries} 2 done (bindings (registry (observerCut True False)))) =
      MkRuntimeSnapshot {name = Nat} {key = Bool} {world = Bool} {error = String} {value = ProgramValue} (localWorld (resultLocal ran))
        (replaceEntries {value = FiberAt Nat Bool ProgramValue Bool String} @{fst fixtureDictionaries} 2 done (bindings (registry (observerCut True True))))
    heads = cong (MkRuntimeSnapshot {name = Nat} {key = Bool} {world = Bool} {error = String} {value = ProgramValue} (localWorld (resultLocal ran)))
      (sym (replaceForeignHead {row = FiberAt Nat Bool ProgramValue Bool String} (fst fixtureDictionaries) 2 5 done fresh (bindings (registry (observerCut True False))) apart))
