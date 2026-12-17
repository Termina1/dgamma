module DGamma.L2R62MovedPhysicalTotal

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R62ThreePhysicalPairs
import DGamma.L2R62SameNativePairCuts
import DGamma.L2R62TransferOwnerTotal
import DGamma.L2R62SplitTotalHead
import DGamma.L2R62ForeignLookupPastPair
import DGamma.L2R62FreshBeginTotal
import DGamma.L2R62EmptyFinishTotal
import DGamma.L2R62TruePublisherFinishTotal

%default total
%unbound_implicits off

||| All six actual moved edges are total: Root5's cuts agree with its
||| retained native pair; Child3 is keyless; Root4's destination is certified
||| using the actual shared callback payload. The explicit telescope binds
||| the checks to the supplied tape, not just to some execution of its word.
export
0 movedPhysicalTotal : {0 start, end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {0 trace : Transitions start end} ->
  (five : PublishedRootLife 5 False start) ->
  (0 childFresh : lookupFiber @{fst fixtureDictionaries} 3 (registry (pubEnd five)) = Just (freshFiber (siblingProgram []) (ChildOf 0))) ->
  (0 fourFresh : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd five)) = Just (freshFiber (publishingRoot True) Root)) ->
  (cut : ThreePhysicalPairs (fst fixtureDictionaries) (snd fixtureDictionaries) 5 3 4 trace) ->
  TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries) trace
movedPhysicalTotal {start} {end} five childFresh fourFresh cut = replace
  {p = TraceComponentsTotal (fst fixtureDictionaries) (snd fixtureDictionaries)}
  (sym (allPhysical cut)) physical
  where
    ne : DecEq Nat
    ne = fst fixtureDictionaries

    ke : DecEq Bool
    ke = snd fixtureDictionaries

    0 cuts : (pubOpened five = firstOpen cut, pubEnd five = firstFinish cut)
    cuts = sameNativePairCuts ne ke 5 start (pubOpened five) (firstOpen cut) (pubEnd five) (firstFinish cut)
      (pubBegan five) (firstBeginChecked cut) (pubFinished five) (firstFinishChecked cut)

    0 actFiveBeginOld : Transition start (pubOpened five)
    actFiveBeginOld = Fired {before = start} {afterState = pubOpened five} ne ke (LBegin 5) LBeginTag (pubBegan five)

    0 actFiveFinishOld : Transition (pubOpened five) (pubEnd five)
    actFiveFinishOld = Fired {before = pubOpened five} {afterState = pubEnd five} ne ke (LAdvance 5) LFinishTag (pubFinished five)

    0 act1 : Transition start (firstOpen cut)
    act1 = Fired {before = start} {afterState = firstOpen cut} ne ke (LBegin 5) LBeginTag (firstBeginChecked cut)

    0 act2 : Transition (firstOpen cut) (firstFinish cut)
    act2 = Fired {before = firstOpen cut} {afterState = firstFinish cut} ne ke (LAdvance 5) LFinishTag (firstFinishChecked cut)

    0 act3 : Transition (firstFinish cut) (secondOpen cut)
    act3 = Fired {before = firstFinish cut} {afterState = secondOpen cut} ne ke (LBegin 3) LBeginTag (secondBeginChecked cut)

    0 act4 : Transition (secondOpen cut) (secondFinish cut)
    act4 = Fired {before = secondOpen cut} {afterState = secondFinish cut} ne ke (LAdvance 3) LFinishTag (secondFinishChecked cut)

    0 act5 : Transition (secondFinish cut) (thirdOpen cut)
    act5 = Fired {before = secondFinish cut} {afterState = thirdOpen cut} ne ke (LBegin 4) LBeginTag (thirdBeginChecked cut)

    0 act6 : Transition (thirdOpen cut) end
    act6 = Fired {before = thirdOpen cut} {afterState = end} ne ke (LAdvance 4) LFinishTag (thirdFinishChecked cut)

    0 openFiveTotal : TransitionComponentTotal ne ke act1
    openFiveTotal = transferOwnerTotal ne ke actFiveBeginOld act1
      (cong (\state => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{ne} 5 (registry state)) (fst cuts)) (fst (splitTotalHead (pubTotal five)))

    0 finishFiveTotal : TransitionComponentTotal ne ke act2
    finishFiveTotal = transferOwnerTotal ne ke actFiveFinishOld act2
      (cong (\state => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{ne} 5 (registry state)) (snd cuts)) (fst (splitTotalHead (snd (splitTotalHead (pubTotal five)))))

    0 childAtStart : lookupFiber @{ne} 3 (registry (firstFinish cut)) = Just (freshFiber (siblingProgram []) (ChildOf 0))
    childAtStart = replace {p = \state => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      @{ne} 3 (registry state) = Just (freshFiber (siblingProgram []) (ChildOf 0))} (snd cuts) childFresh

    0 apart : Not (the Nat 4 = 3)
    apart Refl impossible

    0 fourAtStart : lookupFiber @{ne} 4 (registry (secondFinish cut)) = Just (freshFiber (publishingRoot True) Root)
    fourAtStart = trans (snd (foreignLookupPastPair ne ke 4 3 apart (firstFinish cut)
      (secondOpen cut) (secondFinish cut) (secondBeginChecked cut) (secondFinishChecked cut)))
        (replace {p = \state => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
          @{ne} 4 (registry state) = Just (freshFiber (publishingRoot True) Root)} (snd cuts) fourFresh)

    0 physical : TraceComponentsTotal ne ke (MoreTransitions act1 (MoreTransitions act2
      (MoreTransitions act3 (MoreTransitions act4 (MoreTransitions act5 (MoreTransitions act6 NoTransitions))))))
    physical = case emptyFinishTotal ne ke 3 (ChildOf 0) (firstFinish cut) (secondOpen cut) (secondFinish cut)
      childAtStart (secondBeginChecked cut) (secondFinishChecked cut) of
      (_, enoughChild) => case truePublisherFinishTotal 4 (secondFinish cut) (thirdOpen cut) end
        fourAtStart (thirdBeginChecked cut) (thirdFinishChecked cut) of
        (_ ** (_, _, enoughFour)) => TraceComponentsTotalStep act1 _ openFiveTotal
          (TraceComponentsTotalStep act2 _ finishFiveTotal
            (TraceComponentsTotalStep act3 _ (freshBeginTotal ne ke 3 (ChildOf 0) (MkCoeffectSpec [] UniqueNil) []
              (firstFinish cut) (secondOpen cut) childAtStart (secondBeginChecked cut))
              (TraceComponentsTotalStep act4 _ enoughChild
                (TraceComponentsTotalStep act5 _ (freshBeginTotal ne ke 4 Root (publisherSpec True) [publishingStep True]
                  (secondFinish cut) (thirdOpen cut) fourAtStart (thirdBeginChecked cut))
                  (TraceComponentsTotalStep act6 _ enoughFour TraceComponentsTotalEnd)))))
