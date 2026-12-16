module DGamma.L2R24VectorExercise

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R22TripleCases
import DGamma.L2R22TripleEpisode
import DGamma.L2R22TripleFixture
import DGamma.L2R23MeasuredReach
import DGamma.L2R23TripleMotion
import DGamma.L2R23TripleReached
import DGamma.L2R23TwoDelay
import DGamma.L2R24MeasuredIteration
import DGamma.L2R24TripleFixture
import DGamma.Metatheory
import DGamma.L2R6Phase
import DGamma.L2R20RetireNormalize
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireSquare
import DGamma.L2R21Episode
import DGamma.L2R20RetireScans
import DGamma.L2R23TwoDelayPhases
import Data.List.Elem
import Decidable.Decidable
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Executable old coordinate vector at a producer-owned actual trace.
public export
0 measuredRootVector : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {trace : Transitions initial final} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) -> List Nat
measuredRootVector {name} {key} {world} {error} {value} ne ke trail = map distanceAt (scanRootCatalog 0 trail)
  where
    0 distanceAt : RootCatalogEntry name key world error value -> Nat
    distanceAt entry = rootDistance ne ke trail (catalogOrdinal entry)

||| A finite receipt for four observed native vectors. The producer below
||| supplies these four indices from one abstract measured path, so the
||| record does not elaborate four dependent replay telescopes at once.
public export
record FourMeasuredVectors (source, first, second, third : List Nat) where
  constructor MkFourMeasuredVectors
  0 sourceVector : source = [0,1,2]
  0 firstVector : first = [0,0,2]
  0 secondVector : second = [0,0,1]
  0 thirdVector : third = [0,0,0]

||| Numeric specialization of A26 at its four intrinsically indexed gap
||| triples. No closed run, registry value, or dictionary unfolds here.
export
0 recordFourMeasuredVectors : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {seed, second, third, owner : name} ->
  {a, b, d : Component key value world error} ->
  {initial, boundary, first : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
  {0 seedCheck : checkedApplyAction @{ne} @{ke} (OInsert seed Root a) boundary = Just (OInsertTag, first)} ->
  {0 skipSecond : (s : Nat) -> scanReleaseOrdinals ne ke b 0 s base = []} ->
  {0 skipThird : (s : Nat) -> scanReleaseOrdinals ne ke d 0 s base = []} ->
  (source : TwoBirthRun name key world error value ne ke second third owner b d 1 1 0 first) ->
  (reach : MeasuredTwoDelayReach name key world error value ne ke seed second third owner a b d
    base seedCheck skipSecond skipThird source) ->
  FourMeasuredVectors
    (measuredRootVector ne ke (measuredCursorTrail {ne} {ke} {seed} {seedComp = a} base seedCheck skipSecond skipThird source))
    (measuredRootVector ne ke (measuredCursorTrail {ne} {ke} {seed} {seedComp = a} base seedCheck skipSecond skipThird
      (nextRun (moveSecond (nativeMeasuredPath reach)))))
    (measuredRootVector ne ke (measuredCursorTrail {ne} {ke} {seed} {seedComp = a} base seedCheck skipSecond skipThird
      (nextRun (moveThirdOnce (nativeMeasuredPath reach)))))
    (measuredRootVector ne ke (measuredCursorTrail {ne} {ke} {seed} {seedComp = a} base seedCheck skipSecond skipThird
      (nextRun (moveThirdAgain (nativeMeasuredPath reach)))))
recordFourMeasuredVectors source reach = MkFourMeasuredVectors
  (fst (eachCursorObservation reach source))
  (fst (eachCursorObservation reach (nextRun (moveSecond (nativeMeasuredPath reach)))))
  (fst (eachCursorObservation reach (nextRun (moveThirdOnce (nativeMeasuredPath reach)))))
  (fst (eachCursorObservation reach (nextRun (moveThirdAgain (nativeMeasuredPath reach)))))

||| The four vectors and the original iteration use this same concrete
||| measuredAuthenticTriple carrier. No reference compact cursor is used.
export
0 exercisedAuthenticVectors : FourMeasuredVectors
  (measuredRootVector (fst triDictionaries) (snd triDictionaries)
    (measuredCursorTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)}
      triBase (gRoot4 triChecks) (\s => fst (tripleIndependentReleases s)) (\s => snd (tripleIndependentReleases s))
      tripleNativeCursor))
  (measuredRootVector (fst triDictionaries) (snd triDictionaries)
    (measuredCursorTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)}
      triBase (gRoot4 triChecks) (\s => fst (tripleIndependentReleases s)) (\s => snd (tripleIndependentReleases s))
      (nextRun (moveSecond (nativeMeasuredPath measuredAuthenticTriple)))))
  (measuredRootVector (fst triDictionaries) (snd triDictionaries)
    (measuredCursorTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)}
      triBase (gRoot4 triChecks) (\s => fst (tripleIndependentReleases s)) (\s => snd (tripleIndependentReleases s))
      (nextRun (moveThirdOnce (nativeMeasuredPath measuredAuthenticTriple)))))
  (measuredRootVector (fst triDictionaries) (snd triDictionaries)
    (measuredCursorTrail {ne = fst triDictionaries} {ke = snd triDictionaries} {seed = 4} {seedComp = triLeaf (Just 0)}
      triBase (gRoot4 triChecks) (\s => fst (tripleIndependentReleases s)) (\s => snd (tripleIndependentReleases s))
      (nextRun (moveThirdAgain (nativeMeasuredPath measuredAuthenticTriple)))))
exercisedAuthenticVectors = recordFourMeasuredVectors {ne = fst triDictionaries} {ke = snd triDictionaries}
  {seed = 4} {second = 5} {third = 7} {owner = 0} {a = triLeaf (Just 0)} {b = triLeaf (Just 1)} {d = triLeaf (Just 2)}
  {base = triBase} {seedCheck = gRoot4 triChecks} {skipSecond = \s => fst (tripleIndependentReleases s)}
  {skipThird = \s => snd (tripleIndependentReleases s)} tripleNativeCursor measuredAuthenticTriple
