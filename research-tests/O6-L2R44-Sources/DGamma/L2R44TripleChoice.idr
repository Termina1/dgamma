module DGamma.L2R44TripleChoice

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import Data.Bool
import Data.Nat
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30ThreeReleased
import DGamma.L2R32RawWhole
import DGamma.L2R32RosterStem
import DGamma.L2R41ReleaseTriple
import DGamma.L2R42Anchor
import DGamma.L2R42NormalWord
import DGamma.L2R44Priority
import DGamma.L2R44SourceChoice
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| The physical R30 source supplies True for child 1 and Root4.
||| The witness is at the original ready cut, not the reached endpoint.
export
0 tripleTrueOverlap : SourceOverlap (fst fixtureDictionaries) (registry (tripleCut 2)) (anchorComponent True) 1
tripleTrueOverlap = MkSourceOverlap True (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) Refl Here Here

||| There is only one supported sibling for the actual first root:
||| child 2 offers False; child 3 is the raw keyless sibling.
export
0 noOtherTripleOverlap :
  (sourceOverlapAt (fst fixtureDictionaries) (snd fixtureDictionaries) (registry (tripleCut 2)) (anchorComponent True) 2 = Nothing,
   sourceOverlapAt (fst fixtureDictionaries) (snd fixtureDictionaries) (registry (tripleCut 2)) (anchorComponent True) 3 = Nothing)
noOtherTripleOverlap = (Refl, Refl)

||| The actual source choice reads back actor 1 and True from each
||| presentation. These are selection observations, not native projections.
export
0 tripleChoicesObserved :
  (map (\(Element (actor ** hit) _) => (actor, sharedKey hit)) (chooseReleaseAnchor
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registry (tripleCut 2)) (anchorComponent True) [1,2,3]) = Just (the Nat 1, True),
   map (\(Element (actor ** hit) _) => (actor, sharedKey hit)) (chooseReleaseAnchor
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registry (tripleCut 2)) (anchorComponent True) [3,2,1]) = Just (the Nat 1, True))
tripleChoicesObserved = (Refl, Refl)

||| Selection-only control: same checked source, hypothetical first root
||| advertising both keys. No native run with this changed suffix is claimed.
public export
bothKeyRoot : Component Bool (\key => Unit) Unit String
bothKeyRoot = MkComponent (MkCoeffectSpec [] UniqueNil)
  (MkCoeffectSpec [False, True] (UniqueCons noRepeat (UniqueCons (\none => absurd none) UniqueNil))) []
  where
    0 noRepeat : Elem False [True] -> Void
    noRepeat Here impossible
    noRepeat (There absent) = absurd absent

||| Both actors are genuinely eligible in this separate selector test.
||| The root specification lists False first, but no global key order is used.
export
0 twoEligibleInSelectionControl :
  (map sharedKey (sourceOverlapAt (fst fixtureDictionaries) (snd fixtureDictionaries)
    (registry (tripleCut 2)) bothKeyRoot 1) = Just True,
   map sharedKey (sourceOverlapAt (fst fixtureDictionaries) (snd fixtureDictionaries)
    (registry (tripleCut 2)) bothKeyRoot 2) = Just False)
twoEligibleInSelectionControl = (Refl, Refl)

||| The selector chooses the earlier-ranked eligible actor, even when
||| that actor is last in the independently supplied enumeration.
export
0 twoEligibleTieBreak :
  (map (\(Element (actor ** hit) _) => (actor, sharedKey hit)) (chooseReleaseAnchor
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registry (tripleCut 2)) bothKeyRoot [1,2,3]) = Just (the Nat 1, True),
   map (\(Element (actor ** hit) _) => (actor, sharedKey hit)) (chooseReleaseAnchor
    (fst fixtureDictionaries) (snd fixtureDictionaries) (registry (tripleCut 2)) bothKeyRoot [3,2,1]) = Just (the Nat 1, True))
twoEligibleTieBreak = (Refl, Refl)
