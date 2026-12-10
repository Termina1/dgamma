module DGamma.L2R37OriginalChild

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35ObservedOpening
import DGamma.L2R35LeafSuffix
import DGamma.L2R36InputCursor
import DGamma.L2R36LeafLookups
import DGamma.L2R36SiblingCells
import DGamma.L2R36ReachedCells
import DGamma.L2R37PlacedRoot4
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| On the original AB side of the actual paired extension, the child
||| keeps its active cell and parent. This is a pointwise observation,
||| not full support linearization or a transported placement certificate.
export
0 originalKeepsActiveChild :
  (abEnd : SystemState Nat Bool (\key => Unit) Unit String **
    (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
       (earlyApplicationFinal originalNeutralFinish) abEnd,
     lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
       @{fst fixtureDictionaries} 3 (registry abEnd) =
         Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))))
originalKeepsActiveChild = observe actualPairedRoot4
  where
    0 apart : Elem (the Nat 3) [4] -> Void
    apart Here impossible
    apart (There later) = absurd later
    0 observe :
      (oldBA : SystemState Nat Bool (\key => Unit) Unit String **
       abEnd : SystemState Nat Bool (\key => Unit) Unit String **
       baEnd : SystemState Nat Bool (\key => Unit) Unit String **
       (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
          (earlyApplicationFinal originalNeutralFinish) abEnd,
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldBA baEnd,
        CheckedInputCursor (fst fixtureDictionaries) (siblingState 0) abEnd baEnd)) ->
      (abEnd : SystemState Nat Bool (\key => Unit) Unit String **
        (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
           (earlyApplicationFinal originalNeutralFinish) abEnd,
         lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
           @{fst fixtureDictionaries} 3 (registry abEnd) =
             Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))))
    observe (_ ** abEnd ** _ ** (life, _, _)) = (abEnd **
      (life, trans (leafLifeForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) (the Nat 3) apart life)
        (finishedChildCell originalFinishedCells)))
