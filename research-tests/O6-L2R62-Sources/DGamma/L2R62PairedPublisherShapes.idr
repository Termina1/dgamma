module DGamma.L2R62PairedPublisherShapes

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61TruePublisherHostLife
import DGamma.L2R62ThreePhysicalPairs
import DGamma.L2R62SameNativePairCuts
import DGamma.L2R62ForeignLookupPastPair
import DGamma.L2R62ReachedHostShapes
import DGamma.L2R62ReachHostShapes

%default total
%unbound_implicits off

||| Four physical publisher rule shapes: old Begin and Finish, and the
||| moved Begin and Finish, all using one shared host callback payload.
||| The fresh read on the target is derived across its real Child3 pair.
export
0 pairedPublisherShapes : {0 start, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 left : Transitions start oldEnd} -> {0 right : Transitions start newEnd} ->
  (five : PublishedRootLife 5 False start) ->
  (0 beforeFour : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd five)) = Just (freshFiber (publishingRoot True) Root)) ->
  (old : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 4 3 left) ->
  (new : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 right) ->
  (host : OwnedHostLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (fst fixtureDictionaries) (snd fixtureDictionaries) 4 () **
    (ReachedHostShapes host (firstFinish old) (secondOpen old) (secondFinish old),
     ReachedHostShapes host (secondFinish new) (thirdOpen new) newEnd,
     lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (fiberTable (hostDone host))) = Just ()))
pairedPublisherShapes {start} {newEnd} five beforeFour old new = case truePublisherHostLife 4 of
  (host ** (fresh, installed)) => (host **
    (reachHostShapes host (firstFinish old) (secondOpen old) (secondFinish old) (worldUnit (firstFinish old))
      (trans (rootAtFirst old) (cong Just (sym fresh))) (secondBeginChecked old) (secondFinishChecked old),
     reachHostShapes host (secondFinish new) (thirdOpen new) newEnd (worldUnit (secondFinish new))
      (trans rootAtMovedCut (cong Just (sym fresh))) (thirdBeginChecked new) (thirdFinishChecked new), installed))
  where
    0 worldUnit : (s : SystemState Nat Bool (\_ => Unit) Unit String) -> worldState s = ()
    worldUnit (MkSystemState () _) = Refl

    0 rootAtFirst : {0 finish : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {0 tape : Transitions start finish} -> {a, b : Nat} ->
      (physical : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 a b tape) ->
      lookupFiber @{fst fixtureDictionaries} 4 (registry (firstFinish physical)) = Just (freshFiber (publishingRoot True) Root)
    rootAtFirst physical = replace
      {p = \s => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} 4 (registry s) = Just (freshFiber (publishingRoot True) Root)}
      (snd (sameNativePairCuts (fst fixtureDictionaries) (snd fixtureDictionaries) 5 start
        (pubOpened five) (firstOpen physical) (pubEnd five) (firstFinish physical)
        (pubBegan five) (firstBeginChecked physical) (pubFinished five) (firstFinishChecked physical))) beforeFour

    0 apart : Not (the Nat 4 = 3)
    apart Refl impossible

    0 rootAtMovedCut : lookupFiber @{fst fixtureDictionaries} 4 (registry (secondFinish new)) = Just (freshFiber (publishingRoot True) Root)
    rootAtMovedCut = trans (snd (foreignLookupPastPair (fst fixtureDictionaries) (snd fixtureDictionaries) 4 3 apart
      (firstFinish new) (secondOpen new) (secondFinish new) (secondBeginChecked new) (secondFinishChecked new))) (rootAtFirst new)
