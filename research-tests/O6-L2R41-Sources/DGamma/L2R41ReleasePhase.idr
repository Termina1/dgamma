module DGamma.L2R41ReleasePhase

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4RuntimeBindings
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R29LinkedSiblingRun
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseReplay
import DGamma.L2R30ReleaseBraid
import DGamma.L2R30ThreeReleased
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RawWhole
import DGamma.L2R18HistoryCut
import DGamma.L2R21Episode
import DGamma.L2R32RosterStem
import Data.Fin
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseTriple
import Data.List
import Data.List.Elem
import Data.Bool
import Data.Maybe
import Data.List.Quantifiers
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Compose literal external inputs (same components, not relabelled)
||| and ordered runtime snapshots over the actual chain.
export
0 chainReleaseObservations : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {0 start, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions start leftEnd} -> {right : Transitions start rightEnd} ->
  ReleaseBraidChain {name} {key} {world} {error} {value} ne left right ->
  (SameExternalOrchestration ne left right, runtimeSnapshot leftEnd = runtimeSnapshot rightEnd)
chainReleaseObservations ne (KeepRoute run) = (sameExternalOrchestrationReflexiveSpike ne run, Refl)
chainReleaseObservations ne (BraidMove _ braid) = (braidExternal ne braid, braidSnapshot braid)
chainReleaseObservations ne (BraidBelow edge rest) = case chainReleaseObservations ne rest of
  (external, snapshot) => (sameExternalAppendSpike ne
    (sameExternalOrchestrationReflexiveSpike ne (MoreTransitions edge NoTransitions)) external, snapshot)
chainReleaseObservations ne (ChainMoves first next) = case (chainReleaseObservations ne first, chainReleaseObservations ne next) of
  ((leftExternal, a), (rightExternal, b)) => (sameExternalOrchestrationTransitiveSpike ne leftExternal rightExternal, trans a b)

||| Both literal external Root inputs and the full ordered endpoint
||| snapshot agree, by the linked native chain (not by the word index alone).
export
0 actualTripleReleaseObservations :
  (SameExternalOrchestration (fst fixtureDictionaries) (releaseRouteTrace tripleOriginal)
    (releaseRouteTrace (reorderedRoute actualTripleReversed)),
   runtimeSnapshot (tripleCut 7) = runtimeSnapshot (destination actualTripleReversed))
actualTripleReleaseObservations = chainReleaseObservations (fst fixtureDictionaries)
  (actualBraidChain actualTripleReversed)

||| Rebuild structural forced phases on the [3,2,1] result at the same
||| release cut of the fixed two-root suffix. The final Remove1 genuinely
||| frees True; no equality of internal anchor ordinals is asserted.
export
0 reversedTriplePhases : {end : SystemState Nat Bool (\key => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (tripleCut 2))
    [3,2,1] [(4, anchorComponent True), (5, anchorComponent False)] end) ->
  QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)]
    (appendTransitions (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) (releaseRouteTrace route)) 13
reversedTriplePhases route = quietReachedSummary (fst fixtureDictionaries) (snd fixtureDictionaries) 0 4 (anchorComponent True)
  (appendTransitions prefixThroughSiblingRetirements tripleBootstrap) route
  (frameOnReachedRelease (fst fixtureDictionaries) (snd fixtureDictionaries) 0 1 4 (anchorComponent True) ()
    (registry (tripleCut 2)) [3,2] rawThreeRosterStem tripleAReady
    (reorderReadyRoster (OrderRotate 2 [3]) tripleOtherLeaves) apart True Here Here route)
  rawBeforeRosterQuiet
  where
    0 apart : Not (Elem (the Nat 1) [3,2])
    apart Here impossible
    apart (There Here) impossible
    apart (There (There later)) = absurd later

||| Checked structural phase family and total distance on the **returned**
||| route, without a duplicate fixture or a caller-given desired endpoint.
export
0 actualReversedTriplePhases :
  QuietPrefixReachedPhases Nat Bool Unit String (\k => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    [(4, anchorComponent True), (5, anchorComponent False)]
    (appendTransitions (appendTransitions prefixThroughSiblingRetirements tripleBootstrap)
      (releaseRouteTrace (reorderedRoute actualTripleReversed))) 13
actualReversedTriplePhases = reversedTriplePhases (reorderedRoute actualTripleReversed)

||| Exact registry index after a finite native Delete spine (the proof
||| below extracts the root route at this index from the actual route).
public export
releasedRegistry : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> Registry name key value world error -> List name -> Registry name key value world error
releasedRegistry ne source [] = source
releasedRegistry ne source (n :: later) = releasedRegistry ne (deleteBinding @{ne} n source) later

||| No replay here: return the very RootRoute stored after the last removal.
export
releaseRootSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {ambient : world} -> {source : Registry name key value world error} ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {end : SystemState name key value world error} ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end ->
  RootRoute {name} {key} {world} {error} {value} ne ke roots (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source children)) end
releaseRootSuffix (ReleasesDone suffix) = suffix
releaseRootSuffix (ReleaseStep _ _ rest) = releaseRootSuffix rest

||| The remaining common deletion word preserves an already aligned
||| ordered observation, ignoring only registry uniqueness proofs.
export
0 releaseWordRespectsSnapshot : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ambient : world) -> (left, right : Registry name key value world error) ->
  (word : List name) ->
  (0 same : runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient left) =
    runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient right)) ->
  runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne left word)) =
    runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne right word))
releaseWordRespectsSnapshot ne ambient left right [] same = same
releaseWordRespectsSnapshot ne ambient left right (n :: later) same =
  releaseWordRespectsSnapshot ne ambient (deleteBinding @{ne} n left) (deleteBinding @{ne} n right) later
    (deleteCutCoherent ne n ambient left right same)

||| The root boundary's snapshot across a structural rotation; this is
||| order-sensitive deletion commutation, not an unordered registry quotient.
export
0 rotateReleaseCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (a : name) -> (rest : List name) -> (0 fresh : Not (Elem a rest)) ->
  runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source (a :: rest))) =
    runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source (rest ++ [a])))
rotateReleaseCut ne ambient source a [] fresh = Refl
rotateReleaseCut ne ambient source a (b :: later) fresh = trans
  (releaseWordRespectsSnapshot ne ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source))
    (deleteBinding @{ne} a (deleteBinding @{ne} b source)) later
    (exchangedDeletionCut ne ambient source a b (\same => fresh (replace {p = \n => Elem n (b :: later)} same Here))))
  (rotateReleaseCut ne ambient (deleteBinding @{ne} b source) a later (\seen => fresh (There seen)))

||| Endpoint-independent composition of release-boundary observations.
||| The same script that drives native movement changes only the word index.
export
0 orderReleaseCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner : name) -> (ambient : world) -> (source : Registry name key value world error) ->
  {before, after : List name} -> ReleaseOrder before after ->
  LeafRoster {name} {key} {world} {error} {value} ne owner source before ->
  runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source before)) =
    runtimeSnapshot {name} {key} {world} {error} {value} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source after))
orderReleaseCut ne owner ambient source (OrderIdentity _) roster = Refl
orderReleaseCut ne owner ambient source (OrderRotate a later) (LeafRosterMore _ fresh _) =
  rotateReleaseCut ne ambient source a later fresh
orderReleaseCut ne owner ambient source (OrderBelow a move) (LeafRosterMore _ fresh others) =
  orderReleaseCut ne owner ambient (deleteBinding @{ne} a source) move (rosterAfterDelete ne owner a source fresh others)
orderReleaseCut ne owner ambient source (OrderThen first next) roster = trans
  (orderReleaseCut ne owner ambient source first roster)
  (orderReleaseCut ne owner ambient source next (reorderReadyRoster first roster))

||| Ordered snapshots of any checked root route: before the first root
||| birth, at each native root handover and after the last root.
public export
rootSuffixSnapshots : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {roots : List (name, Component key value world error)} ->
  {source, end : SystemState name key value world error} ->
  RootRoute {name} {key} {world} {error} {value} ne ke roots source end ->
  List (RuntimeSnapshot name key world error value)
rootSuffixSnapshots {source} RootsDone = [runtimeSnapshot source]
rootSuffixSnapshots {source} (RootStep _ _ _ further) = runtimeSnapshot source :: rootSuffixSnapshots further

||| The actual checked release path proves validity at its extracted root
||| boundary. The original source validity covers the empty-spine case.
export
0 releaseRootBoundaryValid : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ambient : world) -> (source : Registry name key value world error) ->
  {children : List name} -> {roots : List (name, Component key value world error)} ->
  {end : SystemState name key value world error} ->
  ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children roots end ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient (releasedRegistry {name} {key} {world} {error} {value} ne source children)) = True
releaseRootBoundaryValid ne ke ambient source (ReleasesDone _) valid = valid
releaseRootBoundaryValid ne ke ambient source (ReleaseStep n checked rest) valid =
  releaseRootBoundaryValid ne ke ambient (deleteBinding @{ne} n source) rest
    (checkedActionTargetValid ne ke (ORemove n) (MkSystemState ambient source)
      (MkSystemState ambient (deleteBinding @{ne} n source)) ORemoveTag checked)

||| Lockstep equality of the actual root handover snapshots. Replaying a
||| checked edge at an aligned valid snapshot determines the observed
||| target, so the independently stored right edge cannot choose another.
export
0 rootSuffixSnapshotsAgree : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {roots : List (name, Component key value world error)} ->
  {leftStart, rightStart, leftEnd, rightEnd : SystemState name key value world error} ->
  (left : RootRoute {name} {key} {world} {error} {value} ne ke roots leftStart leftEnd) ->
  (right : RootRoute {name} {key} {world} {error} {value} ne ke roots rightStart rightEnd) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} rightStart = True) ->
  (0 same : runtimeSnapshot leftStart = runtimeSnapshot rightStart) ->
  rootSuffixSnapshots left = rootSuffixSnapshots right
rootSuffixSnapshotsAgree ne ke RootsDone RootsDone valid same = cong (\s => [s]) same
rootSuffixSnapshotsAgree {name} {key} {world} {error} {value} ne ke {leftStart} {rightStart}
    (RootStep {middle = nextL} root comp checkedL tailL) (RootStep {middle = nextR} _ _ checkedR tailR) valid same =
  case checkedAcrossSnapshot ne ke (OInsert root Root comp) OInsertTag leftStart nextL rightStart checkedL same valid of
    MkCheckedSnapshotStep observed checked exact =>
      consSame same (rootSuffixSnapshotsAgree ne ke tailL tailR
        (checkedActionTargetValid ne ke (OInsert root Root comp) rightStart nextR OInsertTag checkedR)
        (trans (sym exact) (cong runtimeSnapshot (cong snd (justInjective (trans (sym checked) checkedR))))))
  where
    0 consSame : {0 x, y : RuntimeSnapshot name key world error value} ->
      {0 l, r : List (RuntimeSnapshot name key world error value)} ->
      (0 heads : x = y) -> (0 tails : l = r) -> x :: l = y :: r
    consSame Refl Refl = Refl

||| Compares the ordered root suffix and boundary observations of the two
||| supplied checked routes. The right route need not be an interpreter
||| output. Earlier release-witness ordinals may move.
export
0 reorderedRootPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (ambient : world) ->
  (source : Registry name key value world error) -> {before, after : List name} ->
  {roots : List (name, Component key value world error)} -> {leftEnd, rightEnd : SystemState name key value world error} ->
  (move : ReleaseOrder before after) ->
  (left : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source before roots leftEnd) ->
  (right : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source after roots rightEnd) ->
  (roster : LeafRoster {name} {key} {world} {error} {value} ne owner source before) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  rootSuffixSnapshots (releaseRootSuffix left) = rootSuffixSnapshots (releaseRootSuffix right)
reorderedRootPhase ne ke owner ambient source move left right roster valid =
  rootSuffixSnapshotsAgree ne ke (releaseRootSuffix left) (releaseRootSuffix right)
    (releaseRootBoundaryValid ne ke ambient source right valid) (orderReleaseCut ne owner ambient source move roster)

||| This is the original R30 root spine against the spine actually
||| returned after all three composited instructions on [1,2,3].
export
0 actualReversedRootPhaseAgrees :
  rootSuffixSnapshots (releaseRootSuffix tripleOriginal) =
    rootSuffixSnapshots (releaseRootSuffix (reorderedRoute actualTripleReversed))
actualReversedRootPhaseAgrees = reorderedRootPhase (fst fixtureDictionaries) (snd fixtureDictionaries) 0 ()
  (registry (tripleCut 2))
  (OrderThen (OrderRotate 1 [2,3]) (OrderThen (OrderRotate 2 [3,1]) (OrderBelow 3 (OrderRotate 1 [2]))))
  tripleOriginal (reorderedRoute actualTripleReversed) originalTripleRoster
  tripleReleaseSourceValid

||| The release word length is invariant, so the first retained root
||| starts at the same ordinal after any fixed common prefix.
export
0 releaseOrderLength : {name : Type} -> {before, after : List name} -> ReleaseOrder before after -> length before = length after
releaseOrderLength (OrderIdentity _) = Refl
releaseOrderLength {name} (OrderRotate a later) = sym (snocLength later)
  where
    0 snocLength : (word : List name) -> length (word ++ [a]) = S (length word)
    snocLength [] = Refl
    snocLength (_ :: rest) = cong S (snocLength rest)
releaseOrderLength (OrderBelow _ move) = cong S (releaseOrderLength move)
releaseOrderLength (OrderThen first next) = trans (releaseOrderLength first) (releaseOrderLength next)
