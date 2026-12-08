module DGamma.L2R23SelectedMaximum

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedForeignOrchestration
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10UniqueMoveDomain
import DGamma.L2R8NativeWords
import DGamma.L2R11ClassifierSquare
import DGamma.L2R11WordInventory
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R19PhaseStructure
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R22SelectedObservations
import DGamma.L2R23CandidateWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R10PhaseScan
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorTrail
import DGamma.L2R19IndexedCore
import DGamma.L2R20RetireScans
import DGamma.L2R21AlignedBarrier
import DGamma.L2R22Admitted
import DGamma.L2R23ChainWord

%default total
%unbound_implicits off

||| Every actually scanned release is STRICTLY before the bound. This
||| finite extremum argument needs no equality of entire release lists.
export
0 releaseMemberStrictlyBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, bound : Nat) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value trace) ->
  (ord : Nat) -> (0 found : Elem ord (scanReleaseOrdinals ne ke comp offset bound trail)) -> LT ord bound
releaseMemberStrictlyBefore ne ke comp offset bound (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd state) ord found = absurd found
releaseMemberStrictlyBefore ne ke comp offset bound
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail) ord found =
  seen ((offset < bound) && ownChildReleaseStep ne ke comp source action) Refl found
  where
    0 fromLT : (x,y : Nat) -> (0 truth : (x < y) = True) -> LT x y
    fromLT Z Z truth = absurd truth
    fromLT Z (S y) truth = LTESucc LTEZero
    fromLT (S x) Z truth = absurd truth
    fromLT (S x) (S y) truth = LTESucc (fromLT x y truth)
    0 headOrTail : (n : Nat) -> (0 ltHead : LT offset bound) ->
      (0 present : Elem n (offset :: scanReleaseOrdinals ne ke comp (S offset) bound tail)) -> LT n bound
    headOrTail _ ltHead Here = ltHead
    headOrTail n ltHead (There later) = releaseMemberStrictlyBefore ne ke comp (S offset) bound tail n later
    0 seen : (bit : Bool) -> (0 exact : ((offset < bound) && ownChildReleaseStep ne ke comp source action) = bit) ->
      (0 member : Elem ord (scanReleaseOrdinals ne ke comp offset bound
        (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep source (Fired sourceNe sourceKe action tag checked) rest tail))) -> LT ord bound
    seen False exact member = releaseMemberStrictlyBefore ne ke comp (S offset) bound tail ord (replace {p = Elem ord} (rewrite exact in Refl) member)
    seen True exact member = headOrTail ord
      (fromLT offset bound (boolAndLeft (offset < bound) (ownChildReleaseStep ne ke comp source action) exact))
      (replace {p = Elem ord} (rewrite exact in Refl) member)

||| A finite scan's maximum is exact once an actual member meets the upper
||| bound. No equality of the scans or of their order is required.
export
0 attainedReleaseMaximum : (ceiling : Nat) -> (items : List Nat) ->
  (0 each : (n : Nat) -> (0 member : Elem n items) -> LTE n ceiling) ->
  (0 reaches : Elem ceiling items) -> lastReleaseCut items = Just (S ceiling)
attainedReleaseMaximum ceiling [] each reaches = absurd reaches
attainedReleaseMaximum ceiling (x :: xs) each reaches = cong (Just . S) (finish x xs (each x Here) (\n, member => each n (There member)) reaches)
  where
    0 maxBelow : (a,b,cap : Nat) -> (0 left : LTE a cap) -> (0 right : LTE b cap) -> LTE (max a b) cap
    maxBelow a b cap left right = observe (a > b) Refl
      where
        0 observe : (bit : Bool) -> (0 isGreater : (a > b) = bit) -> LTE (max a b) cap
        observe False isGreater = rewrite isGreater in right
        observe True isGreater = rewrite isGreater in left
    0 noHigher : (a,b : Nat) -> (0 under : LTE a b) -> (a > b) = False
    noHigher Z Z under = Refl
    noHigher Z (S b) under = Refl
    noHigher (S a) Z under = absurd under
    noHigher (S a) (S b) (LTESucc under) = noHigher a b under
    0 strictlyHigher : (a,b : Nat) -> (0 under : LT a b) -> (b > a) = True
    strictlyHigher Z Z under = absurd under
    strictlyHigher Z (S b) under = Refl
    strictlyHigher (S a) Z under = absurd under
    strictlyHigher (S a) (S b) (LTESucc under) = strictlyHigher a b under
    0 splitLTE : (a,b : Nat) -> (0 under : LTE a b) -> Either (a = b) (LT a b)
    splitLTE Z Z under = Left Refl
    splitLTE Z (S b) under = Right (LTESucc LTEZero)
    splitLTE (S a) Z under = absurd under
    splitLTE (S a) (S b) (LTESucc under) = case splitLTE a b under of
      Left same => Left (cong S same)
      Right lower => Right (LTESucc lower)
    0 absorbsLeft : (cap, a : Nat) -> (0 under : LTE a cap) -> max cap a = cap
    absorbsLeft cap a under = case splitLTE a cap under of
      Left same => rewrite same in rewrite noHigher cap cap reflexive in Refl
      Right lower => rewrite strictlyHigher a cap lower in Refl
    0 absorbsRight : (cap, a : Nat) -> (0 under : LTE a cap) -> max a cap = cap
    absorbsRight cap a under = rewrite noHigher a cap under in Refl
    0 settled : (rest : List Nat) -> (0 bounded : (n : Nat) -> (0 inRest : Elem n rest) -> LTE n ceiling) ->
      foldl max ceiling rest = ceiling
    settled [] bounded = Refl
    settled (head :: remaining) bounded = rewrite absorbsLeft ceiling head (bounded head Here) in
      settled remaining (\n, inRest => bounded n (There inRest))
    0 finish : (acc : Nat) -> (rest : List Nat) -> (0 under : LTE acc ceiling) ->
      (0 bounded : (n : Nat) -> (0 inRest : Elem n rest) -> LTE n ceiling) -> (0 found : Elem ceiling (acc :: rest)) ->
      foldl max acc rest = ceiling
    finish _ rest under bounded Here = settled rest bounded
    finish acc [] under bounded (There no) = absurd no
    finish acc (_ :: more) under bounded (There Here) = rewrite absorbsRight ceiling acc under in
      settled more (\n, inMore => bounded n (There inMore))
    finish acc (one :: more) under bounded (There (There found)) =
      finish (max acc one) more (maxBelow acc one ceiling under (bounded one Here))
        (\n, inMore => bounded n (There inMore)) (There found)

||| The displaced Remove2 is an actual member of Root5's bounded release
||| scan, on every selected native target. A prefix may contribute other
||| entries; this extremal proof does not need to reconstruct or equate it.
export
0 selectedDisplacedReleaseHit : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) new) ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selectedRoot : passageRoot passage = 4) -> (0 selectedComponent : passageComponent passage = anchorComponent True) ->
  Elem 6 (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail)
selectedDisplacedReleaseHit {last} {new} trail passage atSelectedBirth selectedRoot selectedComponent =
  replace {p = Elem 6} (sym observation) (fromRight historical)
  where
    0 atCut : transitionCount (passagePrefix passage) = 5
    atCut = cong pred atSelectedBirth
    0 alternative : Transitions (passageSource passage) last
    alternative = MoreTransitions (passageNewRoot passage) (MoreTransitions (passageNewCross passage) (passageNewTail passage))
    0 historical : List Nat
    historical = nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0
      (transitionCount (passagePrefix passage)) (passagePrefix passage)
    0 shifted : nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 5 2 alternative = [6]
    shifted = releaseWindowConsObserved (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 5 1
      (passageNewRoot passage) {tail = MoreTransitions (passageNewCross passage) (passageNewTail passage)} {placed = [6]} False
      (rewrite passageNewRootAction passage in Refl)
      (releaseWindowConsObserved (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 6 0
        (passageNewCross passage) {tail = passageNewTail passage} {placed = []} True
        (arbitrarySelectedReleaseBit passage atSelectedBirth selectedRoot selectedComponent) Refl)
    0 observation : scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail = historical ++ [6]
    observation = trans (releaseScanFromWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail)
      (trans (cong (nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7) (sym (passageNewSplit passage)))
        (trans (cong (\b => nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 b
          (appendTransitions (passagePrefix passage) alternative)) (cong (+ 2) (sym atCut)))
          (trans (releaseWindowAppendExact (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 2
            (passagePrefix passage) alternative)
            (cong (historical ++) (trans (cong (\offset => nativeReleaseWindow (fst fixtureDictionaries) (snd fixtureDictionaries)
              (anchorComponent False) offset 2 alternative) (trans (plusZeroRightNeutral (transitionCount (passagePrefix passage))) atCut)) shifted)))))
    0 fromRight : (history : List Nat) -> Elem 6 (history ++ [6])
    fromRight [] = Here
    fromRight (_ :: more) = There (fromRight more)

||| One attained last release suffices for the actual anchor and KeyForces
||| evidence after Root4's crossing, without comparing full historical scans.
export
0 root5AnchorFromMaximalHit : {initial, final : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions initial final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 catalog : scanRootCatalog 0 trail = [MkRootCatalogEntry 5 4 (anchorComponent True), MkRootCatalogEntry 7 5 (anchorComponent False)]) ->
  (0 hit : Elem 6 (scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail)) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 7 = Just 7,
   Elem (MkRootCatalogEntry 7 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 7)
root5AnchorFromMaximalHit trail catalog hit =
  (trans (cong (\entries => lastReleaseCut (concatMap (\entry => scanReleaseOrdinals (fst fixtureDictionaries)
      (snd fixtureDictionaries) (catalogComponent entry) 0 (catalogOrdinal entry) trail)
      (filter (\entry => catalogOrdinal entry <= 7) entries))) catalog)
    (attainedReleaseMaximum 6 (earlier ++ laterOnly) bounded (addRight earlier hit)),
   replace {p = Elem (MkRootCatalogEntry 7 5 (anchorComponent False))} (sym catalog) (There Here),
   KeyForces {ordinal = 7} (replace {p = Elem 7} (sym (cong (map catalogOrdinal) catalog)) (There Here))
    (rewrite catalog in rewrite nonempty laterOnly hit in Refl))
  where
    0 earlier : List Nat
    earlier = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 5 trail
    0 laterOnly : List Nat
    laterOnly = scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail
    0 nonempty : (items : List Nat) -> (0 item : Elem 6 items) -> not (null items) = True
    nonempty [] item = absurd item
    nonempty (_ :: _) item = Refl
    0 addRight : (prefixItems : List Nat) -> (0 which : Elem 6 laterOnly) -> Elem 6 (prefixItems ++ laterOnly)
    addRight [] which = which
    addRight (_ :: rest) which = There (addRight rest which)
    0 splitMembership : (n : Nat) -> (l, r : List Nat) -> (0 whereIn : Elem n (l ++ r)) -> Either (Elem n l) (Elem n r)
    splitMembership n [] r whereIn = Right whereIn
    splitMembership _ (_ :: _) r Here = Left Here
    splitMembership n (h :: t) r (There later) = case splitMembership n t r later of
      Left first => Left (There first)
      Right last => Right last
    0 underSix : {n : Nat} -> (0 beforeSeven : LT n 7) -> LTE n 6
    underSix (LTESucc enough) = enough
    0 bounded : (n : Nat) -> (0 whereIn : Elem n (earlier ++ laterOnly)) -> LTE n 6
    bounded n whereIn = case splitMembership n earlier laterOnly whereIn of
      Left first => lteSuccRight (lteSuccLeft (releaseMemberStrictlyBefore (fst fixtureDictionaries) (snd fixtureDictionaries)
        (anchorComponent True) 0 5 trail n first))
      Right last => underSix (releaseMemberStrictlyBefore (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent False) 0 7 trail n last)

||| No destination in the entire selected native Root4 class can provide
||| Root5's actual structural phase. Both its native catalog membership and
||| true forcedness are derived. This does not identify an old word-only
||| admitted move with a common-prefix passage.
export
0 selectedNativeRoot5Obstruction : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) new) ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selectedRoot : passageRoot passage = 4) -> (0 selectedComponent : passageComponent passage = anchorComponent True) ->
  (Elem (MkRootCatalogEntry 7 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 7,
   Not (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     trail (MkRootCatalogEntry 7 5 (anchorComponent False))))
selectedNativeRoot5Obstruction trail passage atSelectedBirth selectedRoot selectedComponent =
  case root5AnchorFromMaximalHit trail
    (trans (catalogFromNativeLabels 0 trail)
      (trans (cong (labelCatalog 0) (selectedRoot4NativeWord trail passage atSelectedBirth selectedRoot selectedComponent)) Refl))
    (selectedDisplacedReleaseHit trail passage atSelectedBirth selectedRoot selectedComponent) of
    (cut, member, forced) => (member, forced,
      \phase => phasePenultimateRootContradiction phase 5 4 (anchorComponent True) cut
        (snd (advancedRoot4Crossing passage atSelectedBirth selectedRoot selectedComponent)))

||| The displaced actual child release still belongs to actor0 on every
||| selected native pair, independently of new edge dictionaries.
export
0 selectedDisplacedPhaseOwner : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selectedRoot : passageRoot passage = 4) -> (0 selectedComponent : passageComponent passage = anchorComponent True) ->
  phaseActionOwner (fst fixtureDictionaries) (passageNewMiddle passage) (transitionAction (passageNewCross passage)) = Just 0
selectedDisplacedPhaseOwner passage atSelectedBirth selectedRoot selectedComponent =
  rewrite trans (passageNewCrossAction passage) (fst (advancedRoot4Crossing passage atSelectedBirth selectedRoot selectedComponent)) in
  rewrite arbitrarySelectedChild2Lookup passage atSelectedBirth inserted in Refl
  where
    0 inserted : transitionAction (passageNewRoot passage) = OInsert 4 Root (anchorComponent True)
    inserted = trans (passageNewRootAction passage) (trans (cong (\root => OInsert root Root (passageComponent passage)) selectedRoot)
      (cong (OInsert 4 Root) selectedComponent))
