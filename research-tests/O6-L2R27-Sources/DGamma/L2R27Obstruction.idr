module DGamma.L2R27Obstruction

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
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6IterationObligations
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R10UniqueMoveDomain
import DGamma.L2R16AnchorStates
import DGamma.L2R19PhaseStructure
import DGamma.L2R19IndexedCore
import DGamma.L2R20Frontier
import DGamma.L2R26RawCandidate
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R27Unique
import DGamma.L2R27Candidate
import DGamma.L2R27ImmutableLifetime
import DGamma.L2R27ReleaseMaximum
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine B declaration at Remove2@10 in any native realization. In
||| particular the parent’s LFinish and the candidate’s Root4@9 are crossed
||| by immutable history, with independently chosen writer dictionaries.
export
0 licensedChildBAtCandidateRemove : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (registeredState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = registeredAlternative) ->
  RawBirthRelease Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) 2 0 (anchorComponent False) run 4 10
licensedChildBAtCandidateRemove trail labels = independentlyObservedRelease (fst fixtureDictionaries) 2 0 (anchorComponent False)
  trail registeredAlternative labels [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3]
  [registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 8, registeredAction 10] 10 Refl Refl Refl
  [(), (), (), (), apart]
  where
    0 apart : Not (the Nat 2 = 4)
    apart Refl impossible

||| B's hit at 10 attains the true maximum of the whole ranked-prefix
||| catalog, so later Root5 is genuinely key-forced with exclusive cut 11.
export
0 registeredAlternativeAnchor : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (registeredState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = registeredAlternative) ->
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11 = Just 11,
   Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11)
registeredAlternativeAnchor trail labels = case adjacentHitForcesAndAttains (fst fixtureDictionaries) (snd fixtureDictionaries)
  trail 10 5 (anchorComponent False) member (rawBirthReleaseHit (fst fixtureDictionaries) (snd fixtureDictionaries)
    2 0 (anchorComponent False) trail (licensedChildBAtCandidateRemove trail labels) Refl) of
  (anchor, forced) => (anchor, member, forced)
  where
    0 member : Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail)
    member = replace {p = Elem (MkRootCatalogEntry 11 5 (anchorComponent False))} (sym (registeredAlternativeCatalog trail labels)) (There (There Here))

||| The independently checked candidate cannot provide Root5's structural
||| phase: exact native release at 10 and actual Root4 at 9 split its core.
export
0 registeredAlternativeNoPhase : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (registeredState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = registeredAlternative) ->
  (Elem (MkRootCatalogEntry 11 5 (anchorComponent False)) (scanRootCatalog 0 trail),
   ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) trail 11,
   Not (ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
     trail (MkRootCatalogEntry 11 5 (anchorComponent False))))
registeredAlternativeNoPhase trail labels = case registeredAlternativeAnchor trail labels of
  (anchor, member, forced) => (member, forced, \phase => phasePenultimateRootContradiction phase
    9 4 (anchorComponent True) anchor (trans (nativeActionAtWord trail 9) (trans (cong (\word => head' (drop 9 word)) labels) Refl)))

||| Exact unchanged old auxiliary, refuted on the registered whole run.
export
0 registeredDeniesOldUniqueMove : Not (GeneralAdmittedMoveExistenceUnique (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail)
registeredDeniesOldUniqueMove producer =
  case producer registeredUnique (fst (snd registeredValidity)) (MkFrontNormal True (cong fst registeredSourceBits) Refl)
    (MkForcedRootNeverRetired True (cong snd registeredSourceBits) Refl)
    (\entry, member, forced => registeredPhases entry member forced)
    (MkRootCatalogEntry 10 4 (anchorComponent True)) (fst registeredSelected) (fst (snd registeredSelected))
    (\entry, member, earlier, forced => registeredEarlierPlaced entry member earlier forced)
    (replace {p = LT 0} (sym (snd (snd registeredSelected))) (LTESucc LTEZero)) of
    (nextFinal ** nextRun ** nextTrail ** step ** (selected, atSelected, front, never, phases)) =>
      case registeredAlternativeNoPhase nextTrail (registeredMoveWord step atSelected) of
        (member, forced, noPhase) => noPhase (phases (MkRootCatalogEntry 11 5 (anchorComponent False)) member forced)
