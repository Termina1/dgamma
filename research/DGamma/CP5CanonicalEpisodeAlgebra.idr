module DGamma.CP5CanonicalEpisodeAlgebra

import DGamma.Core
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP3Support
import DGamma.Unified
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20OrientedPermutationSpike
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

public export
resumeEpisode : {state : Type} -> PartialMap state -> Maybe state -> Maybe state
resumeEpisode episode Nothing = Nothing
resumeEpisode episode (Just current) = episode current

||| Denotation of the lifecycle suffix, after the common input front.
||| Episode denotations include registrations and their attached controls.
public export
runCanonicalEpisodes : {name, state : Type} ->
  (name -> PartialMap state) -> List name -> Maybe state -> Maybe state
runCanonicalEpisodes episode [] current = current
runCanonicalEpisodes episode (actor :: rest) current =
  runCanonicalEpisodes episode rest (resumeEpisode (episode actor) current)

0 resumeRelated : {state : Type} -> {related : state -> state -> Type} ->
  {left, right : Maybe state} -> (leftEpisode, rightEpisode : PartialMap state) ->
  (step : {x, y : state} -> related x y ->
    PartialRelated state related (leftEpisode x) (rightEpisode y)) ->
  PartialRelated state related left right ->
  PartialRelated state related (resumeEpisode leftEpisode left) (resumeEpisode rightEpisode right)
resumeRelated leftEpisode rightEpisode step PartialUndefined = PartialUndefined
resumeRelated leftEpisode rightEpisode step (PartialDefined previous) = step previous

||| Lockstep comparison needs only the one-episode law, not any assertion
||| about complete runs. The left name is interpreted in the common namespace.
export
0 runCanonicalEpisodesTogether : {name, state : Type} -> {related : state -> state -> Type} ->
  (leftEpisode, rightEpisode : name -> PartialMap state) -> (align : name -> name) ->
  (step : (actor : name) -> {x, y : state} -> related x y ->
    PartialRelated state related (leftEpisode (align actor) x) (rightEpisode actor y)) ->
  (rightOrder : List name) -> {left, right : Maybe state} ->
  PartialRelated state related left right ->
  PartialRelated state related
    (runCanonicalEpisodes leftEpisode (map align rightOrder) left)
    (runCanonicalEpisodes rightEpisode rightOrder right)
runCanonicalEpisodesTogether leftEpisode rightEpisode align step [] inputs = inputs
runCanonicalEpisodesTogether leftEpisode rightEpisode align step (actor :: rest) inputs =
  runCanonicalEpisodesTogether leftEpisode rightEpisode align step rest
    (resumeRelated (leftEpisode (align actor)) (rightEpisode actor) (step actor) inputs)

0 canonicalEpisodesRespect : {name, state : Type} ->
  (eq : Equivalence state) -> (episode : name -> PartialMap state) ->
  (respect : (actor : name) -> PartialMapsRelated eq (episode actor) (episode actor)) ->
  (order : List name) -> {left, right : Maybe state} ->
  PartialRelated state (relation eq) left right ->
  PartialRelated state (relation eq)
    (runCanonicalEpisodes episode order left) (runCanonicalEpisodes episode order right)
canonicalEpisodesRespect eq episode respect [] inputs = inputs
canonicalEpisodesRespect eq episode respect (actor :: rest) inputs =
  canonicalEpisodesRespect eq episode respect rest
    (resumeRelated (episode actor) (episode actor) (respect actor) inputs)

0 resumeAfterEpisode : {state : Type} -> (after, before : PartialMap state) -> (x : state) ->
  resumeEpisode after (before x) = partialCompose after before x
resumeAfterEpisode after before x = observed (before x) Refl
  where
    0 observed : (result : Maybe state) -> before x = result ->
      resumeEpisode after (before x) = partialCompose after before x
    observed Nothing exact = rewrite exact in Refl
    observed (Just y) exact = rewrite exact in Refl

0 adjacentEpisodes : {name, state : Type} ->
  (eq : Equivalence state) -> (episode : name -> PartialMap state) ->
  (respect : (actor : name) -> PartialMapsRelated eq (episode actor) (episode actor)) ->
  (front : List name) -> (left, right : name) -> (suffix : List name) ->
  PartialCommute eq (episode right) (episode left) -> (initial : Maybe state) ->
  PartialRelated state (relation eq)
    (runCanonicalEpisodes episode (front ++ (left :: right :: suffix)) initial)
    (runCanonicalEpisodes episode (front ++ (right :: left :: suffix)) initial)
adjacentEpisodes eq episode respect [] left right suffix commute Nothing =
  canonicalEpisodesRespect eq episode respect suffix PartialUndefined
adjacentEpisodes eq episode respect [] left right suffix commute (Just start) =
  canonicalEpisodesRespect eq episode respect suffix
    {left = resumeEpisode (episode right) (episode left start)}
    {right = resumeEpisode (episode left) (episode right start)}
    (rewrite resumeAfterEpisode (episode right) (episode left) start in
     rewrite resumeAfterEpisode (episode left) (episode right) start in commute start)
adjacentEpisodes eq episode respect (actor :: front) left right suffix commute initial =
  adjacentEpisodes eq episode respect front left right suffix commute (resumeEpisode (episode actor) initial)

||| Compose optional cut relations, allowing the last comparison to use a
||| different relation (in particular, equivalence across a name bijection).
export
0 composeEpisodeObservations : {state : Type} ->
  {same, related : state -> state -> Type} -> {x, y, z : Maybe state} ->
  (compose : {a, b, c : state} -> same a b -> related b c -> related a c) ->
  PartialRelated state same x y -> PartialRelated state related y z ->
  PartialRelated state related x z
composeEpisodeObservations compose PartialUndefined PartialUndefined = PartialUndefined
composeEpisodeObservations compose (PartialDefined ab) (PartialDefined bc) =
  PartialDefined (compose ab bc)

||| Thm 73(2), lines 2363–2365: lift the Lemma 71 diamonds through the
||| unchanged prefixes and suffixes, then compose along the licensed path.
||| No intermediate native trace or endpoint comparison is an input.
export
0 canonicalPermutationPreserves : {name, state : Type} ->
  (eq : Equivalence state) -> (episode : name -> PartialMap state) ->
  (respect : (actor : name) -> PartialMapsRelated eq (episode actor) (episode actor)) ->
  {licence : name -> name -> Type} ->
  (diamond : (left, right : name) -> (0 allowed : licence left right) ->
    PartialCommute eq (episode right) (episode left)) ->
  {source, target : List name} -> LicensedActorPermutation name licence source target ->
  (initial : Maybe state) ->
  PartialRelated state (relation eq) (runCanonicalEpisodes episode source initial)
    (runCanonicalEpisodes episode target initial)
canonicalPermutationPreserves eq episode respect diamond LicensedActorDone Nothing =
  canonicalEpisodesRespect eq episode respect _ PartialUndefined
canonicalPermutationPreserves eq episode respect diamond LicensedActorDone (Just start) =
  canonicalEpisodesRespect eq episode respect _ (PartialDefined (reflexive eq start))
canonicalPermutationPreserves eq episode respect diamond
  (LicensedActorStep (MkAdjacentActorOrderSwap front left right suffix Refl Refl distinct) allowed rest) initial =
    composeEpisodeObservations (transitive eq)
      (adjacentEpisodes eq episode respect front left right suffix (diamond left right allowed) initial)
      (canonicalPermutationPreserves eq episode respect diamond rest initial)

||| The native notion of cut equivalence includes effect tables and every
||| control field, but does not compare the registration list's order.
public export
canonicalCutEquivalence : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> DecEq key -> Equivalence (SystemState name key value world error)
canonicalCutEquivalence {name} {key} {world} {error} {value} nameEq keyEq =
  MkEquivalence (SystemEquivalent name key world error value nameEq keyEq)
    (systemEquivalentReflexive nameEq keyEq) systemEquivalentSymmetric systemEquivalentTransitive

||| Compose a same-name cut with a cut related by Lemma 56. This proof
||| accounts for each native observation, rather than assuming that a change
||| of episode order preserves the name correspondence.
export
0 canonicalCutThenRenamed : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (renaming : NameBijection name) ->
  {first, middle, last : SystemState name key value world error} ->
  SystemEquivalent name key world error value nameEq keyEq first middle ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq renaming middle last ->
  SystemEquivalentByRenaming name key world error value nameEq keyEq renaming first last
canonicalCutThenRenamed {name} {key} {world} {error} {value} nameEq keyEq renaming same renamed =
  MkSystemEquivalentByRenaming
    (trans (ambientExact (effectsEquivalent same)) (renamedAmbient renamed))
    (\actor, keyName => trans
      (tableLookup keyName (effectTables (projectEffectState @{nameEq} first) actor)
        (effectTables (projectEffectState @{nameEq} middle) actor)
        (tablesExact (effectsEquivalent same) actor))
      (renamedTables renamed actor keyName))
    (\actor => controls (controlPointwise (controlsEquivalent same) actor) (renamedControls renamed actor))
  where
    0 tableLookup : (keyName : key) -> (l, r : CoeffectContext key value) ->
      bindings l = bindings r -> lookupBinding @{keyEq} keyName l = lookupBinding @{keyEq} keyName r
    tableLookup k (MkCoeffectContext entries _) (MkCoeffectContext others _) eq =
      cong (lookupEntries @{keyEq} k) eq

    0 lifecycle : {deps : List key} -> {provision : CoeffectSpec key} ->
      {l, m, r : Lifecycle key value world error name deps provision} ->
      LifecycleControlRelated l m -> LifecycleRelatedBy renaming m r -> LifecycleRelatedBy renaming l r
    lifecycle (InactiveControls sameOutcome) (RenamedInactive mappedOutcome) =
      RenamedInactive (trans sameOutcome mappedOutcome)
    lifecycle (ReloadingControls sameRest sameUndo Refl) (RenamedReloading mappedRest mappedUndo mappedView) =
      RenamedReloading (trans sameRest mappedRest)
        (\s => localStateRuntimeTransitive (sameUndo s) (mappedUndo s)) mappedView
    lifecycle (ActiveControls sameUndo Refl) (RenamedActive mappedUndo mappedView) =
      RenamedActive {error} (\s => localStateRuntimeTransitive (sameUndo s) (mappedUndo s)) mappedView
    lifecycle (UnloadingControls sameUndo Refl sameOutcome) (RenamedUnloading mappedUndo mappedView mappedOutcome) =
      RenamedUnloading (\s => localStateRuntimeTransitive (sameUndo s) (mappedUndo s)) mappedView
        (trans sameOutcome mappedOutcome)

    0 controls : {l, m, r : Maybe (Fiber name key value world error)} ->
      FiberControlMaybeRelated l m -> MaybeFiberRelatedBy renaming m r -> MaybeFiberRelatedBy renaming l r
    controls NoControlFibers RenamedAbsent = RenamedAbsent
    controls (SomeControlFibers (FibersControlRelated parent _ lRetired mRetired lTable mTable lLife mLife Refl retired life))
      (RenamedPresent (RenamedFibers _ rParent _ rRetired _ rTable _ rLife mappedParent mappedRetired mappedLife)) =
        RenamedPresent (RenamedFibers parent rParent lRetired rRetired lTable rTable lLife rLife
          mappedParent (trans retired mappedRetired) (lifecycle life mappedLife))

||| Local hypotheses of the canonical-order argument, after choosing names
||| for corresponding births. The two maps need not allocate the same names.
||| `episodeDiamond` uses Lemma 71; `episodeEquivariance` is the matched
||| episode law (Lemma 56 and the fixed yields of Definition 60).
public export
record CanonicalEpisodeSemantics
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (renaming : NameBijection name) (licence : name -> name -> Type) where
  constructor MkCanonicalEpisodeSemantics
  leftEpisode : name -> PartialMap (SystemState name key value world error)
  rightEpisode : name -> PartialMap (SystemState name key value world error)
  0 episodeRespects : (actor : name) ->
    PartialMapsRelated (canonicalCutEquivalence nameEq keyEq) (leftEpisode actor) (leftEpisode actor)
  0 episodeDiamond : (left, right : name) -> (0 allowed : licence left right) ->
    PartialCommute (canonicalCutEquivalence nameEq keyEq) (leftEpisode right) (leftEpisode left)
  0 episodeEquivariance : (rightActor : name) -> {l, r : SystemState name key value world error} ->
    SystemEquivalentByRenaming name key world error value nameEq keyEq renaming l r ->
    PartialRelated (SystemState name key value world error)
      (SystemEquivalentByRenaming name key world error value nameEq keyEq renaming)
      (leftEpisode (renameBackward renaming rightActor) l) (rightEpisode rightActor r)
