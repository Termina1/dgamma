module DGamma.L2R37PlacedRoot4

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35LeafSuffix
import DGamma.L2R36InputCursor
import DGamma.L2R36SiblingCells
import DGamma.L2R36PlacedPair
import DGamma.L2R37LeafValid
import DGamma.L2R37Root4
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Apply the extension to R36's one returned pair. The old trace values
||| are recovered from its exact input cursor; no alternate trajectory is
||| staged. Both newly checked suffixes are returned with the new cursor.
export
0 actualPairedRoot4 :
  (oldBA : SystemState Nat Bool (\key => Unit) Unit String **
   abEnd : SystemState Nat Bool (\key => Unit) Unit String **
   baEnd : SystemState Nat Bool (\key => Unit) Unit String **
   (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
      (earlyApplicationFinal originalNeutralFinish) abEnd,
    EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldBA baEnd,
    CheckedInputCursor (fst fixtureDictionaries) (siblingState 0) abEnd baEnd))
actualPairedRoot4 = usePlacement actualSiblingPlacement
  where
    0 extend : {0 oldAB, oldBA : SystemState Nat Bool (\key => Unit) Unit String} ->
      (prior : CheckedInputCursor (fst fixtureDictionaries) (siblingState 0) oldAB oldBA) ->
      (left : (abEnd : SystemState Nat Bool (\key => Unit) Unit String **
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldAB abEnd)) ->
      (right : (baEnd : SystemState Nat Bool (\key => Unit) Unit String **
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldBA baEnd)) ->
      (abEnd : SystemState Nat Bool (\key => Unit) Unit String **
       baEnd : SystemState Nat Bool (\key => Unit) Unit String **
       (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldAB abEnd,
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldBA baEnd,
        CheckedInputCursor (fst fixtureDictionaries) (siblingState 0) abEnd baEnd))
    extend prior (abEnd ** left) (baEnd ** right) = (abEnd ** baEnd **
      (left, right, extendInputCursorByLife (fst fixtureDictionaries) (snd fixtureDictionaries) prior left right))
    0 usePlacement : (payload :
      (cut : SystemState Nat Bool (\key => Unit) Unit String **
       route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
         (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
         [2,1] [(4, anchorComponent True), (5, anchorComponent False)] cut **
       final : SystemState Nat Bool (\key => Unit) Unit String **
       life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] cut final **
       PlacedSiblingPair
         (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace siblingOriginalRoute))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair))
         (appendTransitions (appendTransitions siblingPrefix (releaseRouteTrace route))
           (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)))) ->
      (oldBA : SystemState Nat Bool (\key => Unit) Unit String **
       abEnd : SystemState Nat Bool (\key => Unit) Unit String **
       baEnd : SystemState Nat Bool (\key => Unit) Unit String **
       (EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4]
          (earlyApplicationFinal originalNeutralFinish) abEnd,
        EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] oldBA baEnd,
        CheckedInputCursor (fst fixtureDictionaries) (siblingState 0) abEnd baEnd))
    usePlacement (cut ** route ** final ** life ** placed) = (final **
      extend (inputCursor (placedCursor placed))
        (startSupportedRoot4 (earlyApplicationFinal originalNeutralFinish)
          (originalFinishedRegistry placed)
          (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) originalNeutralPair))
        (startSupportedRoot4 final (actualFinishedRegistry placed)
          (singletonLeafValid (fst fixtureDictionaries) (snd fixtureDictionaries) life)))
