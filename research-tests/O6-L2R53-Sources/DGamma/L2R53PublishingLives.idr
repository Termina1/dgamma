module DGamma.L2R53PublishingLives

import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

%default total
%unbound_implicits off

||| Operation-built expected cells for the new original branch. The two
||| real Finishes do not use the historical empty-program root cells.
public export
publishingLifeCut : Fin 7 -> SystemState Nat Bool (\_ => Unit) Unit String
publishingLifeCut index = cut index
  where
  neutral : Fiber Nat Bool (\_ => Unit) Unit String
  neutral = freshFiber (siblingProgram []) (ChildOf 0)
  writeFiber : Nat -> Fiber Nat Bool (\_ => Unit) Unit String ->
    SystemState Nat Bool (\_ => Unit) Unit String -> SystemState Nat Bool (\_ => Unit) Unit String
  writeFiber actor fiber before = MkSystemState ()
    (replaceBinding @{fst fixtureDictionaries} actor fiber (registry before))
  publisherOpen : Bool -> Fiber Nat Bool (\_ => Unit) Unit String
  publisherOpen key = setFiberLifecycle (freshFiber (publishingRoot key) Root)
    (Reloading [publishingStep key] id EmptyView)
  publisherFinish : Bool -> Fiber Nat Bool (\_ => Unit) Unit String
  publisherFinish key = setFiberRuntime (publisherOpen key) (publisherTable key)
    (Active (pushLocalUndo @{snd fixtureDictionaries} (publisherSpec key) id
      (\(MkLocalState world _) => MkLocalState world
        (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec key) emptyContext))) EmptyView)
  openChild, finishChild, openFour, finishFour, openFive, finishFive : SystemState Nat Bool (\_ => Unit) Unit String
  openChild = writeFiber 3 (setFiberLifecycle neutral (Reloading [] id EmptyView)) (publishingRootCut 2)
  finishChild = writeFiber 3 (setFiberLifecycle neutral (Active id EmptyView)) openChild
  openFour = writeFiber 4 (publisherOpen True) finishChild
  finishFour = writeFiber 4 (publisherFinish True) openFour
  openFive = writeFiber 5 (publisherOpen False) finishFour
  finishFive = writeFiber 5 (publisherFinish False) openFive
  cut : Fin 7 -> SystemState Nat Bool (\_ => Unit) Unit String
  cut 0 = publishingRootCut 2
  cut 1 = openChild
  cut 2 = finishChild
  cut 3 = openFour
  cut 4 = finishFour
  cut 5 = openFive
  cut 6 = finishFive
