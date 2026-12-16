module DGamma.L2R23TripleReached

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Phase
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R21Episode
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleCases
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23TwoDelay
import DGamma.L2R23TwoDelayPhases
import DGamma.L2R23TripleMotion
import DGamma.L2R23ChainWord
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Construct the reached two-delay trajectory from the authentic source
||| and the actual selected child label, without closed replay reduction.
export
0 generatedTripleMotion : TwoDelayPath Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
  5 7 0 (triLeaf (Just 1)) (triLeaf (Just 2)) tripleSeedPrefix tripleNativeCursor
generatedTripleMotion = followTwoDelays (fst triDictionaries) (snd triDictionaries) 5 7 0
  (triLeaf (Just 1)) (triLeaf (Just 2)) tripleSeedPrefix tripleNativeCursor apart foreignThird
  where
    0 nativeFirst : chainWord (beforeSecondTrace tripleNativeCursor) = [ORetire 2]
    nativeFirst = Refl
    0 onlyChild : {n : Nat} -> [the (Action Nat Nat (\key => Unit) Unit String) (ORetire n)] = [ORetire 2] -> n = 2
    onlyChild eq = cong actionOwner (fst (consInjective eq))
    0 apart : Not (lastDelayChild (beforeSecondRun tripleNativeCursor) = 7)
    apart eq = no (trans (sym (onlyChild (trans (sym (singletonDelayWord (beforeSecondRun tripleNativeCursor))) nativeFirst))) eq)
      where
        0 no : Not (the Nat 2 = 7)
        no Refl impossible
    0 foreignThird : Not (the Nat 0 = 7)
    foreignThird Refl impossible

||| The two later components have no own historical release. The released
||| child actually declared only key 0. Bounds are the physical scan bounds.
export
0 tripleIndependentReleases : (bound : Nat) ->
  (scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 1)) 0 bound triBase = [],
   scanReleaseOrdinals (fst triDictionaries) (snd triDictionaries) (triLeaf (Just 2)) 0 bound triBase = [])
tripleIndependentReleases 0 = (Refl, Refl)
tripleIndependentReleases 1 = (Refl, Refl)
tripleIndependentReleases 2 = (Refl, Refl)
tripleIndependentReleases 3 = (Refl, Refl)
tripleIndependentReleases 4 = (Refl, Refl)
tripleIndependentReleases (S (S (S (S (S later))))) = (Refl, Refl)

||| Both measurements and phases read this same produced cursor trail.
public export
0 tripleCursorTrail : {p, q, r : Nat} ->
  (run : TwoBirthRun Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
    5 7 0 (triLeaf (Just 1)) (triLeaf (Just 2)) p q r (triState 6)) ->
  DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Nat Unit String (\key => Unit)
    (appendTransitions (episodePrefixTrace triReleaseEpisode)
      (MoreTransitions (Fired (fst triDictionaries) (snd triDictionaries) (OInsert 4 Root (triLeaf (Just 0))) OInsertTag (gRoot4 triChecks))
        (twoRunTrace run)))
tripleCursorTrail run = orderedWholeTrail {nameEq = fst triDictionaries} {keyEq = snd triDictionaries} {seed = 4} {firstComp = triLeaf (Just 0)}
  triBase (gRoot4 triChecks) (twoRunObservation triBase (\bound => fst (tripleIndependentReleases bound))
    (\bound => snd (tripleIndependentReleases bound)) run)

||| Native motion together with a source-constructed phase family at any
||| of its cursors. Keep the cursor abstract until it is consumed; there is
||| no reduction of the entire three-hop result to compute a phase.
public export
record TriplePhasedMotion where
  constructor MkTriplePhasedMotion
  tripleHops : TwoDelayPath Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
    5 7 0 (triLeaf (Just 1)) (triLeaf (Just 2)) tripleSeedPrefix tripleNativeCursor
  0 phaseAtTripleCursor : {p, q, r : Nat} ->
    (run : TwoBirthRun Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
      5 7 0 (triLeaf (Just 1)) (triLeaf (Just 2)) p q r (triState 6)) ->
    RetireSchedulePhaseFamily (fst triDictionaries) (snd triDictionaries) (tripleCursorTrail run)

||| Inhabit the joint terminal using native replay, not the retroactively
||| compared compact fixture. The phases use the real shared release.
export
0 reachedTriplePhasedMotion : TriplePhasedMotion
reachedTriplePhasedMotion = MkTriplePhasedMotion generatedTripleMotion phases
  where
    0 phases : {p, q, r : Nat} ->
      (run : TwoBirthRun Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
        5 7 0 (triLeaf (Just 1)) (triLeaf (Just 2)) p q r (triState 6)) ->
      RetireSchedulePhaseFamily (fst triDictionaries) (snd triDictionaries) (tripleCursorTrail run)
    phases run entry member forced = twoDelayCursorPhases {ne = fst triDictionaries} {ke = snd triDictionaries}
      {seed = 4} {second = 5} {third = 7} {owner = 0} {seedComp = triLeaf (Just 0)}
      {secondComp = triLeaf (Just 1)} {thirdComp = triLeaf (Just 2)} triBase triReady (gRoot4 triChecks)
      (\bound => fst (tripleIndependentReleases bound)) (\bound => snd (tripleIndependentReleases bound)) run entry member forced
