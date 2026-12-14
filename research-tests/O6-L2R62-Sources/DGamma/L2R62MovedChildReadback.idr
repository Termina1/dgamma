module DGamma.L2R62MovedChildReadback

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R53NativePublisher
import DGamma.L2R62ThreePhysicalPairs
import DGamma.L2R62SameNativePairCuts
import DGamma.L2R62ForeignLookupPastPair
import DGamma.L2R62EmptyFinishTotal

%default total
%unbound_implicits off

||| Child3 becomes Active at its own moved Finish and stays that same
||| row through both later Root4 rules. The read is about the actual
||| target, not a row recovered by equating final snapshots.
export
0 movedChildReadback : {0 cut, end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 tail : Transitions cut end} -> (five : PublishedRootLife 5 False cut) ->
  (0 beforeChild : lookupFiber @{fst fixtureDictionaries} 3 (registry (pubEnd five)) = Just (freshFiber (siblingProgram []) (ChildOf 0))) ->
  (pairs : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 tail) ->
  (lookupFiber @{fst fixtureDictionaries} 3 (registry (secondFinish pairs)) =
      Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)),
   lookupFiber @{fst fixtureDictionaries} 3 (registry end) =
      Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView)))
movedChildReadback {cut} {end} five beforeChild pairs = (atOwnFinish,
  trans (snd (foreignLookupPastPair (fst fixtureDictionaries) (snd fixtureDictionaries) 3 4 apart
    (secondFinish pairs) (thirdOpen pairs) end (thirdBeginChecked pairs) (thirdFinishChecked pairs))) atOwnFinish)
  where
    0 apart : Not (the Nat 3 = 4)
    apart Refl impossible

    0 fresh : lookupFiber @{fst fixtureDictionaries} 3 (registry (firstFinish pairs)) = Just (freshFiber (siblingProgram []) (ChildOf 0))
    fresh = replace {p = \x => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{fst fixtureDictionaries} 3 (registry x) = Just (freshFiber (siblingProgram []) (ChildOf 0))}
      (snd (sameNativePairCuts (fst fixtureDictionaries) (snd fixtureDictionaries) 5 cut
        (pubOpened five) (firstOpen pairs) (pubEnd five) (firstFinish pairs)
        (pubBegan five) (firstBeginChecked pairs) (pubFinished five) (firstFinishChecked pairs))) beforeChild

    0 atOwnFinish : lookupFiber @{fst fixtureDictionaries} 3 (registry (secondFinish pairs)) =
      Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
    atOwnFinish = fst (emptyFinishTotal (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (ChildOf 0)
      (firstFinish pairs) (secondOpen pairs) (secondFinish pairs) fresh (secondBeginChecked pairs) (secondFinishChecked pairs))
