module DGamma.CP5O20BlockResolverFrameSpike

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5ProviderHeadObservedSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionControlCore
import Data.List
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.CP5O19ActivationResolutionSpike
import DGamma.CP5O19InsertObservationSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP4DeletionFrameCore
import DGamma.CP5O20RightOpeningTransportSpike
import DGamma.CP5O20SelectorResolverFrameSpike
import DGamma.CP5O20SupportedReferenceSpike
import DGamma.CP5O20BeginObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Installed evidence yields physical presence by one explicit primitive
||| lookup observation. No existential fiber producer is eliminated.
export
0 o20InstalledLookupPresentObserved :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) ->
  (state : SystemState name key value world error) ->
  (installedAt {name} {key} {value} {world} {error} @{nameEq} actor state = True) ->
  (observed : Maybe (Fiber name key value world error)) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state) = observed) ->
  (isJust (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)) = True)
o20InstalledLookupPresentObserved {name} {key} {world} {error} {value} nameEq actor state installed Nothing found =
  absurd (trans (sym (the (installedAt {name} {key} {value} {world} {error} @{nameEq} actor state = False)
    (rewrite found in Refl))) installed)
o20InstalledLookupPresentObserved nameEq actor state installed (Just fiber) found = rewrite found in Refl

||| The native owned head of an installed segment preserves a disjoint
||| dependency resolver. Its immutable component is transported from the
||| ACTUAL segment endpoint through InstalledTrace, not supplied per cut.
export
0 o20InstalledHeadResolverObserved :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  (before, middle, finalState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, middle)) ->
  (actionOwner action = actor) ->
  (rest : Transitions middle finalState) ->
  (installedAt {name} {key} {value} {world} {error} @{nameEq} actor before = True) ->
  InstalledTrace name key world error value nameEq keyEq actor rest ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (observed : Maybe (Fiber name key value world error)) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before) = observed) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry middle) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20InstalledHeadResolverObserved {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState
  action tag checked owned rest installed tailInstalled lastFiber lastFound excluded Nothing found =
    absurd (trans (sym (the (installedAt {name} {key} {value} {world} {error} @{nameEq} actor before = False)
      (rewrite found in Refl))) installed)
o20InstalledHeadResolverObserved {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState
  action tag checked owned rest installed tailInstalled lastFiber lastFound excluded (Just old) found =
    o19ResolvePresentLocalUpdate nameEq keyEq deps actor (registry before) (registry middle) old found
      (o20InstalledLookupPresentObserved nameEq actor middle (installedTraceStart tailInstalled)
        (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry middle)) Refl)
      (replace {p = \selected => RegistryLocalUpdate name key world error value nameEq selected (registry before) (registry middle)} owned
        (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq action before middle tag
          (checkedActionProjects nameEq keyEq action before middle tag checked))))
      (\wanted, needed, provided => excluded wanted needed
        (replace {p = \component => Elem wanted (dependencies (componentProvisions component))}
          (sym (installedTracePreservesComponent nameEq keyEq actor (MoreTransitions (Fired nameEq keyEq action tag checked) rest)
            (InstalledStep action tag checked rest installed tailInstalled) old lastFiber found lastFound)) provided))

||| Observe the actual installed source exactly once at the native boundary.
export
0 o20InstalledHeadResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  (before, middle, finalState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} action before = Just (tag, middle)) ->
  (actionOwner action = actor) ->
  (rest : Transitions middle finalState) ->
  (installedAt {name} {key} {value} {world} {error} @{nameEq} actor before = True) ->
  InstalledTrace name key world error value nameEq keyEq actor rest ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry middle) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20InstalledHeadResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState
  action tag checked owned rest installed tailInstalled lastFiber lastFound excluded =
    o20InstalledHeadResolverObserved nameEq keyEq actor deps before middle finalState action tag checked owned rest
      installed tailInstalled lastFiber lastFound excluded
      (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry before)) Refl

||| Project both equations from ONE producer-owned resolver observation.
export
0 o20ResolverObservationFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (before, afterState : Registry name key value world error) ->
  O19ResolutionObservation name key world error value nameEq keyEq deps before afterState ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps afterState =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps before)
o20ResolverObservationFrame nameEq keyEq deps before afterState observed =
  trans (resolutionAfter observed) (sym (resolutionBefore observed))

||| A genuine checked child/root insertion is resolver-inert because the
||| native inserted fiber is inactive. No activation-domain premise is used.
export
0 o20NativeInsertionResolverFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (child : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} (OInsert child parent component) before = Just (tag, afterState)) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry afterState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20NativeInsertionResolverFrame nameEq keyEq deps child parent component before afterState tag checked =
  o20ResolverObservationFrame nameEq keyEq deps (registry before) (registry afterState)
    (o19ResolutionAfterCheckedInsert nameEq keyEq deps child parent component before afterState tag checked)

||| LEGACY-CONDITIONAL physical actor-body resolver preservation. InstalledTrace supplies
||| survival AND transports every native owner's immutable component to the
||| real endpoint. LegacyActorOnly classifies every head; yielded native
||| insertions are inert without a child-provision-disjointness assumption.
||| Only endpoint declaration disjointness remains as the semantic input.
export
0 o20InstalledActorBodyResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  {first, finalState : SystemState name key value world error} ->
  (body : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  LegacyActorOnly actor body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry first))
o20InstalledActorBodyResolver nameEq keyEq actor deps NoTransitions installed only lastFiber lastFound excluded = Refl
o20InstalledActorBodyResolver {first} {finalState} nameEq keyEq actor deps _
  (InstalledStep {middle} action tag checked rest installed tailInstalled)
  (LegacyActorStep _ _ lifecycle owned only) lastFiber lastFound excluded =
    trans (o20InstalledActorBodyResolver nameEq keyEq actor deps rest tailInstalled only lastFiber lastFound excluded)
      (o20InstalledHeadResolver nameEq keyEq actor deps first middle finalState action tag checked
        (trans (sym (o19TransitionActorOwner (Fired nameEq keyEq action tag checked))) owned) rest
        installed tailInstalled lastFiber lastFound excluded)
o20InstalledActorBodyResolver {name} {key} {world} {error} {value} {first} nameEq keyEq actor deps _
  (InstalledStep {middle} action tag checked rest installed tailInstalled)
  (LegacyActorYield {child} {childComponent} _ _ yielded only) lastFiber lastFound excluded =
    trans (o20InstalledActorBodyResolver nameEq keyEq actor deps rest tailInstalled only lastFiber lastFound excluded)
      (o20NativeInsertionResolverFrame nameEq keyEq deps child (ChildOf actor) childComponent first middle tag
        (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate first = Just (tag, middle)} yielded checked))

||| The checked Begin producer's own exact destination yields the actual
||| post-opening owner lookup. No unrelated target fiber or new view is chosen.
export
0 o20BeginObservedAfterLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, afterState : SystemState name key value world error) ->
  (observed : O20BeginObservation name key world error value nameEq keyEq actor before afterState) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry afterState) =
    Just (MkFiber (beginObservedComponent observed) (beginObservedParent observed) False (beginObservedTable observed)
      (Reloading (componentProgram (beginObservedComponent observed)) id (beginObservedView observed))))
o20BeginObservedAfterLookup {name} {key} {world} {error} {value} nameEq keyEq actor before afterState
  (MkO20BeginObservation component parent table view found resolved afterExact) =
    trans (sym (cong (\state => lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry state)) afterExact))
      (lookupReplacedFiber actor (MkFiber component parent False table (Inactive Nothing))
        (MkFiber component parent False table (Reloading (componentProgram component) id view)) (registry before) found)

||| Carry the actual opening's component across the entire installed body.
||| This discharges the internal immutable-component frame, not a relation
||| to a separately chosen original fixed reference endpoint.
export
0 o20BeginObservedEndpointComponent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  (before, start, finalState : SystemState name key value world error) ->
  (observed : O20BeginObservation name key world error value nameEq keyEq actor before start) ->
  (body : Transitions start finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  (fiberComponent lastFiber = beginObservedComponent observed)
o20BeginObservedEndpointComponent nameEq keyEq actor before start finalState observed body installed lastFiber lastFound =
  installedTracePreservesComponent nameEq keyEq actor body installed
    (MkFiber (beginObservedComponent observed) (beginObservedParent observed) False (beginObservedTable observed)
      (Reloading (componentProgram (beginObservedComponent observed)) id (beginObservedView observed)))
    lastFiber (o20BeginObservedAfterLookup nameEq keyEq actor before start observed) lastFound

||| Opening resolver frame from the native Begin and its own observation.
||| Endpoint disjointness is carried BACK through the installed body; source
||| and successor owner lookups are both the opening producer's equations.
export
0 o20InstalledOpeningResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  (before, start, finalState : SystemState name key value world error) ->
  BeginStep nameEq keyEq actor before start ->
  (observed : O20BeginObservation name key world error value nameEq keyEq actor before start) ->
  (body : Transitions start finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry start) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20InstalledOpeningResolver nameEq keyEq actor deps before start finalState opening observed body installed lastFiber lastFound excluded =
  o19ResolvePresentLocalUpdate nameEq keyEq deps actor (registry before) (registry start)
    (MkFiber (beginObservedComponent observed) (beginObservedParent observed) False (beginObservedTable observed) (Inactive Nothing))
    (beginObservedFound observed) (cong isJust (o20BeginObservedAfterLookup nameEq keyEq actor before start observed))
    (systemRegistryUpdate (applyActionLocalUpdate nameEq keyEq (LBegin actor) before start LBeginTag
      (checkedActionProjects nameEq keyEq (LBegin actor) before start LBeginTag (beginEquation opening))))
    (\wanted, needed, provided => excluded wanted needed
      (replace {p = \component => Elem wanted (dependencies (componentProvisions component))}
        (sym (o20BeginObservedEndpointComponent nameEq keyEq actor before start finalState observed body installed lastFiber lastFound)) provided))

||| The entire real opening+body resolver frame. Actual Begin is observed
||| here, once; component/survival premises are derived inside the segment.
export
0 o20WholeInstalledBlockResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  (before, start, finalState : SystemState name key value world error) ->
  BeginStep nameEq keyEq actor before start ->
  (body : Transitions start finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  LegacyActorOnly actor body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20WholeInstalledBlockResolver nameEq keyEq actor deps before start finalState opening body installed only lastFiber lastFound excluded =
  trans (o20InstalledActorBodyResolver nameEq keyEq actor deps body installed only lastFiber lastFound excluded)
    (o20InstalledOpeningResolver nameEq keyEq actor deps before start finalState opening
      (o20ObserveActualBegin nameEq keyEq actor before start opening) body installed lastFiber lastFound excluded)

||| Native InstalledTrace already owns the exact aligned evaluator dictionaries.
||| Expose this structural consequence rather than requesting it separately.
export
0 o20InstalledBodyAligned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, finalState : SystemState name key value world error} ->
  (body : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  AlignedTransitions name key world error value nameEq keyEq body
o20InstalledBodyAligned nameEq keyEq actor NoTransitions installed = AlignedEnd
o20InstalledBodyAligned nameEq keyEq actor _ (InstalledStep action tag checked rest installed tailInstalled) =
  AlignedStep action tag checked rest (o20InstalledBodyAligned nameEq keyEq actor rest tailInstalled)

||| Actual earlier right Begin across an entire installed left block. Both
||| primitive frames are produced. The exact zero-gap and child-exclusion
||| predicates remain INPUTS; this is not lane2's relocation/zero-gap cure.
export
0 o20DisjointBlockObservedEarlierBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (rightObserved : O20BeginObservation name key world error value nameEq keyEq right rightBefore rightStart) ->
  (body : Transitions leftStart leftEnd) ->
  InstalledTrace name key world error value nameEq keyEq left body ->
  LegacyActorOnly left body -> NoGeneratedChild right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted (dependencies (componentDependencies (beginObservedComponent rightObserved))) ->
    Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
o20DisjointBlockObservedEarlierBegin nameEq keyEq left right distinct leftBefore leftStart leftEnd _ rightStart
  opening rightObserved body installed only excluded NoTransitions empty wellFormed lastFiber lastFound disjoint =
    o20RightBeginAtEarlierObservation nameEq keyEq right leftBefore leftEnd rightStart rightObserved wellFormed
      (o20PhysicalLeftBlockOwnerFrame nameEq keyEq left right distinct leftBefore leftStart leftEnd leftEnd opening body
        (o20InstalledBodyAligned nameEq keyEq left body installed) only excluded NoTransitions empty)
      (sym (o20WholeInstalledBlockResolver nameEq keyEq left (dependencies (componentDependencies (beginObservedComponent rightObserved)))
        leftBefore leftStart leftEnd opening body installed only lastFiber lastFound disjoint))
o20DisjointBlockObservedEarlierBegin nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
  opening rightObserved body installed only excluded (MoreTransitions step rest) Refl wellFormed lastFiber lastFound disjoint impossible

||| Execute the actual right-opening observer, not a caller-provided view.
export
0 o20DisjointBlockActualEarlierBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (rightOpening : BeginStep nameEq keyEq right rightBefore rightStart) ->
  (body : Transitions leftStart leftEnd) ->
  InstalledTrace name key world error value nameEq keyEq left body ->
  LegacyActorOnly left body -> NoGeneratedChild right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted (dependencies (componentDependencies (beginObservedComponent (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening)))) ->
    Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
o20DisjointBlockActualEarlierBegin nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
  opening rightOpening body installed only excluded gap empty wellFormed lastFiber lastFound disjoint =
    o20DisjointBlockObservedEarlierBegin nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
      opening (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening)
      body installed only excluded gap empty wellFormed lastFiber lastFound disjoint

||| Fixed-reference incomparability now produces BOTH frames across the WHOLE
||| native opening+installed body, including every yielded insertion. Only
||| TWO endpoint/reference component attachments remain explicit; all inner
||| immutable transport and survival are derived. ZeroGap/child exclusion and
||| source well-formedness remain honest physical premises, not outputs.
export
0 o20IncomparableInstalledEarlierBegin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (reference : SystemState name key value world error) ->
  (referenceLeft, referenceRight : Fiber name key value world error) ->
  (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (rightOpening : BeginStep nameEq keyEq right rightBefore rightStart) ->
  (body : Transitions leftStart leftEnd) ->
  InstalledTrace name key world error value nameEq keyEq left body ->
  LegacyActorOnly left body -> NoGeneratedChild right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
  (fiberComponent lastFiber = fiberComponent referenceLeft) ->
  (beginObservedComponent (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening) = fiberComponent referenceRight) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry reference) = Just referenceLeft) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} right (registry reference) = Just referenceRight) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} left reference = True) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} right reference = True) ->
  Not (O20SupportedPath name key world error value nameEq keyEq reference left right) ->
  CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
o20IncomparableInstalledEarlierBegin nameEq keyEq left right distinct reference referenceLeft referenceRight
  leftBefore leftStart leftEnd rightBefore rightStart opening rightOpening body installed only excluded gap empty wellFormed
  lastFiber lastFound leftStatic rightStatic leftFound rightFound leftSupported rightSupported noPath =
    o20DisjointBlockActualEarlierBegin nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
      opening rightOpening body installed only excluded gap empty wellFormed lastFiber lastFound
      (\wanted, needed, provided => o20IncomparableDeclarations nameEq keyEq reference left right referenceLeft referenceRight
        leftFound rightFound leftSupported rightSupported noPath wanted
        (replace {p = \component => Elem wanted (dependencies (componentDependencies component))} rightStatic needed)
        (replace {p = \component => Elem wanted (dependencies (componentProvisions component))} leftStatic provided))

||| Lift a recursive retirement frame through the native ordered-entry head.
||| Observe the actual name decision. At the selected entry compare both
||| provider computations at the SAME checked candidate guard.
export
0 o20RetireEntriesStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) ->
  (actor, current : name) -> (old, fiber : Fiber name key value world error) ->
  (rest : List (Binding name (FiberAt name key value world error))) ->
  (decision : Dec (actor = current)) -> (decEq @{nameEq} actor current = decision) ->
  (lookupEntries @{nameEq} actor (Bind current fiber :: rest) = Just old) ->
  ((lookupEntries @{nameEq} actor rest = Just old) ->
    providerIn {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted
      (replaceEntries @{nameEq} actor (retireFiber old) rest) =
    providerIn {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted rest) ->
  (providerIn {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted
      (replaceEntries @{nameEq} actor (retireFiber old) (Bind current fiber :: rest)) =
   providerIn {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted (Bind current fiber :: rest))
o20RetireEntriesStep nameEq keyEq wanted actor _ old (MkFiber component parent flag table lifecycle) rest
  (Yes Refl) decision found tailFrame =
    rewrite decision in
    rewrite sym (justInjective (trans (sym (rewrite decision in Refl)) found)) in
      case providerHeadObserved nameEq keyEq wanted actor component parent flag table lifecycle rest of
        MkProviderHeadObserved True guard beforeHead retiredHead => trans retiredHead (sym beforeHead)
        MkProviderHeadObserved False guard beforeHead retiredHead => trans retiredHead (sym beforeHead)
o20RetireEntriesStep nameEq keyEq wanted actor current old fiber rest (No distinct) decision found tailFrame =
  rewrite decision in o19ProviderHeadObserved nameEq keyEq wanted current fiber
    (replaceEntries @{nameEq} actor (retireFiber old) rest) rest
    (isActive (fiberLifecycle fiber) && memberKey @{keyEq} wanted (ownedValues (fiberTable fiber))) Refl
    (tailFrame (trans (sym (rewrite decision in Refl)) found))

||| Retirement changes only the flag at the actual located entry. Preserve
||| native provider order and the full resolver candidate at each head.
export
0 o20RetireEntriesProvider :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (wanted : key) ->
  (actor : name) -> (old : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (lookupEntries @{nameEq} actor entries = Just old) ->
  (providerIn {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted
      (replaceEntries @{nameEq} actor (retireFiber old) entries) =
   providerIn {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted entries)
o20RetireEntriesProvider nameEq keyEq wanted actor old [] found = Refl
o20RetireEntriesProvider nameEq keyEq wanted actor old (Bind current fiber :: rest) found =
  o20RetireEntriesStep nameEq keyEq wanted actor current old fiber rest
    (decEq @{nameEq} actor current) Refl found
    (o20RetireEntriesProvider nameEq keyEq wanted actor old rest)

||| Lift the entry-wise retirement frame through the concrete resolver's
||| provider observations and dependency-list recursion.
export
0 o20ResolveRetiredRegistry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (actor : name) -> (old : Fiber name key value world error) ->
  (source : Registry name key value world error) ->
  (lookupFiber @{nameEq} actor source = Just old) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps
      (replaceBinding @{nameEq} actor (retireFiber old) source) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps source)
o20ResolveRetiredRegistry nameEq keyEq [] actor old source found = Refl
o20ResolveRetiredRegistry {name} {key} {world} {error} {value} nameEq keyEq (wanted :: rest) actor old
  source@(MkCoeffectContext entries unique) found =
    o19ResolveHeadObserved nameEq keyEq wanted rest (replaceBinding @{nameEq} actor (retireFiber old) source) source
      (providerOf {name} {key} {value} {world} {error} @{nameEq} @{keyEq} wanted source)
      (o20RetireEntriesProvider nameEq keyEq wanted actor old entries found) Refl
      (o20ResolveRetiredRegistry nameEq keyEq rest actor old source found)

||| Native retirement is resolver-inert even for an active provider.
||| Decode the checked evaluator result, not a caller-chosen post-state.
export
0 o20NativeRetirementResolverFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (actor : name) -> (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction @{nameEq} @{keyEq} (ORetire actor) before = Just (tag, afterState)) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry afterState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20NativeRetirementResolverFrame nameEq keyEq deps actor (MkSystemState ambient source) afterState tag checked =
  case retireSuccessView nameEq keyEq actor ambient source tag afterState
    (checkedActionProjects nameEq keyEq (ORetire actor) (MkSystemState ambient source) afterState tag checked) of
      MkRetireSuccessView old found => o20ResolveRetiredRegistry nameEq keyEq deps actor old source found

||| Native removal is resolver-inert because its actual deleted fiber was
||| inactive. The checked removal supplies both its guard and source lookup.
export
0 o20NativeRemovalResolverFrame :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (deps : List key) ->
  (actor : name) -> (before, afterState : SystemState name key value world error) -> (tag : RuleTag) ->
  (checkedApplyAction @{nameEq} @{keyEq} (ORemove actor) before = Just (tag, afterState)) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry afterState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20NativeRemovalResolverFrame nameEq keyEq deps actor (MkSystemState ambient source) afterState tag checked =
  case removeSuccessView nameEq keyEq actor ambient source tag afterState
    (checkedActionProjects nameEq keyEq (ORemove actor) (MkSystemState ambient source) afterState tag checked) of
      MkRemoveSuccessView (MkFiber component parent flag table (Inactive outcome)) found removable noChild =>
        resolveViewInactiveDelete nameEq keyEq deps actor component parent flag table outcome source found
      MkRemoveSuccessView (MkFiber component parent False table lifecycle) found removable noChild =>
        case removable of Refl impossible
      MkRemoveSuccessView (MkFiber component parent True table (Reloading rest accumulator view)) found removable noChild =>
        case removable of Refl impossible
      MkRemoveSuccessView (MkFiber component parent True table (Active accumulator view)) found removable noChild =>
        case removable of Refl impossible
      MkRemoveSuccessView (MkFiber component parent True table (Unloading accumulator view outcome)) found removable noChild =>
        case removable of Refl impossible

||| Consume all seven native edge classes at the exact installed source.
||| Only lifecycle steps use the endpoint declaration exclusion; child and
||| root orchestration are resolver-inert independently of their owner.
export
0 o20ExpandedInstalledEdgeResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  {coreFirst, coreLast : SystemState name key value world error} ->
  {core : Transitions coreFirst coreLast} ->
  (before, middle, finalState : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, middle)) ->
  O19AttachedEdge name key world error value nameEq actor core
    (Fired {before} {afterState = middle} nameEq keyEq action tag checked) ->
  (rest : Transitions middle finalState) ->
  (installedAt @{nameEq} actor before = True) ->
  InstalledTrace name key world error value nameEq keyEq actor rest ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry middle) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedLifecycle lifecycle owned) rest installed tailInstalled lastFiber lastFound excluded =
    o20InstalledHeadResolver nameEq keyEq actor deps before middle finalState action tag checked
      (trans (sym (o19TransitionActorOwner (Fired nameEq keyEq action tag checked))) owned)
      rest installed tailInstalled lastFiber lastFound excluded
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedChildInsert child component inserted) rest installed tailInstalled lastFiber lastFound excluded =
    o20NativeInsertionResolverFrame nameEq keyEq deps child (ChildOf actor) component before middle tag
      (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate before = Just (tag, middle)} inserted checked)
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedChildRetire child fiber found parent inserted) rest installed tailInstalled lastFiber lastFound excluded =
    o20NativeRetirementResolverFrame nameEq keyEq deps child before middle tag
      (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate before = Just (tag, middle)} inserted checked)
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedChildRemove child fiber found parent inserted) rest installed tailInstalled lastFiber lastFound excluded =
    o20NativeRemovalResolverFrame nameEq keyEq deps child before middle tag
      (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate before = Just (tag, middle)} inserted checked)
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedRootInsert root component prior inserted forced) rest installed tailInstalled lastFiber lastFound excluded =
    o20NativeInsertionResolverFrame nameEq keyEq deps root Root component before middle tag
      (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate before = Just (tag, middle)} inserted checked)
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedRootRetire root fiber prior bundled found parent inserted) rest installed tailInstalled lastFiber lastFound excluded =
    o20NativeRetirementResolverFrame nameEq keyEq deps root before middle tag
      (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate before = Just (tag, middle)} inserted checked)
o20ExpandedInstalledEdgeResolver {name} {key} {world} {error} {value} nameEq keyEq actor deps before middle finalState action tag checked
  (AttachedRootRemove root fiber prior bundled found parent inserted) rest installed tailInstalled lastFiber lastFound excluded =
    o20NativeRemovalResolverFrame nameEq keyEq deps root before middle tag
      (replace {p = \candidate => checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq} candidate before = Just (tag, middle)} inserted checked)

||| Consume the grammar scan and the InstalledTrace on the SAME trace.
||| The shared final fiber is transported through the real installed suffix.
export
0 o20ExpandedInstalledScanResolver :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  {coreFirst, coreLast, first, finalState : SystemState name key value world error} ->
  {core : Transitions coreFirst coreLast} ->
  (body : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  O19AttachedScan name key world error value nameEq actor core body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry first))
o20ExpandedInstalledScanResolver nameEq keyEq actor deps NoTransitions installed AttachedScanEnd lastFiber lastFound excluded = Refl
o20ExpandedInstalledScanResolver {first} {finalState} nameEq keyEq actor deps _
  (InstalledStep {middle} action tag checked rest installed tailInstalled)
  (AttachedScanStep _ _ edge later) lastFiber lastFound excluded =
    trans (o20ExpandedInstalledScanResolver nameEq keyEq actor deps rest tailInstalled later lastFiber lastFound excluded)
      (o20ExpandedInstalledEdgeResolver nameEq keyEq actor deps first middle finalState action tag checked
        edge rest installed tailInstalled lastFiber lastFound excluded)

||| Expanded counterpart of o20InstalledActorBodyResolver. This has exactly
||| the production-grammar contract of the first archived obligation field.
||| No extra legacy/owner/root premise is used by resolver equality itself.
export
0 o20InstalledActorBodyResolverExpanded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  {first, finalState : SystemState name key value world error} ->
  (body : Transitions first finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  ActorLifecycleOnly nameEq actor body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry first))
o20InstalledActorBodyResolverExpanded nameEq keyEq actor deps body installed only lastFiber lastFound excluded =
  case o19ObserveAttachedBody nameEq actor body only of
    ObservedCoreBody core scan =>
      o20ExpandedInstalledScanResolver nameEq keyEq actor deps core installed scan lastFiber lastFound excluded
    ObservedBundledBody core bundle scan =>
      o20ExpandedInstalledScanResolver nameEq keyEq actor deps (appendTransitions core bundle) installed scan lastFiber lastFound excluded

||| Expanded counterpart of o20WholeInstalledBlockResolver. The actual
||| opening and the entire attached production body retain the same resolver.
export
0 o20WholeInstalledBlockResolverExpanded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
  (before, start, finalState : SystemState name key value world error) ->
  BeginStep nameEq keyEq actor before start ->
  (body : Transitions start finalState) ->
  InstalledTrace name key world error value nameEq keyEq actor body ->
  ActorLifecycleOnly nameEq actor body ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
   resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
o20WholeInstalledBlockResolverExpanded nameEq keyEq actor deps before start finalState opening body installed only lastFiber lastFound excluded =
  trans (o20InstalledActorBodyResolverExpanded nameEq keyEq actor deps body installed only lastFiber lastFound excluded)
    (o20InstalledOpeningResolver nameEq keyEq actor deps before start finalState opening
      (o20ObserveActualBegin nameEq keyEq actor before start opening) body installed lastFiber lastFound excluded)

||| Additional physical exclusion for early right Begin, NOT needed for
||| either resolver equality. The three checks forbid only the newly admitted
||| right-owned root insertion and native controls; the pre-existing
||| NoGeneratedChild hypothesis still handles yielded child insertion.
public export
record O20AttachedRightOwnerExclusion
  (name, key, world, error : Type) (value : key -> Type) (right : name)
  {first, finalState : SystemState name key value world error}
  (body : Transitions first finalState) where
  constructor MkO20AttachedRightOwnerExclusion
  0 excludesRightRootInsert :
    {before, afterState : SystemState name key value world error} ->
    (step : Transition before afterState) -> OccursIn step body ->
    (component : Component key value world error) -> Not (transitionAction step = OInsert right Root component)
  0 excludesRightRetire :
    {before, afterState : SystemState name key value world error} ->
    (step : Transition before afterState) -> OccursIn step body -> Not (transitionAction step = ORetire right)
  0 excludesRightRemove :
    {before, afterState : SystemState name key value world error} ->
    (step : Transition before afterState) -> OccursIn step body -> Not (transitionAction step = ORemove right)

||| Eliminate the original generated-child restriction at an exact native
||| occurrence. The separate root/control exclusion is not smuggled into it.
export
0 o20NoGeneratedChildAtOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (right : name) ->
  {first, finalState, before, afterState : SystemState name key value world error} ->
  {body : Transitions first finalState} ->
  NoGeneratedChild right body ->
  (step : Transition before afterState) -> OccursIn step body ->
  (parent : name) -> (component : Component key value world error) ->
  Not (transitionAction step = OInsert right (ChildOf parent) component)
o20NoGeneratedChildAtOccurrence right (NoGeneratedChildStep _ _ rejected _) _ OccursHere parent component same =
  rejected parent component same
o20NoGeneratedChildAtOccurrence right (NoGeneratedChildStep _ _ _ later) step (OccursLater occurs) parent component same =
  o20NoGeneratedChildAtOccurrence right later step occurs parent component same

||| Native occurrence analysis combines the original child restriction and
||| the named right-root/control exclusion. These premises describe actions,
||| not lookup equality, resolver equality or Begin success.
export
0 o20ExpandedActorBodyForeignOwners :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (left, right : name) -> Not (right = left) ->
  {first, finalState : SystemState name key value world error} ->
  (body : Transitions first finalState) -> ActorLifecycleOnly nameEq left body ->
  NoGeneratedChild right body -> O20AttachedRightOwnerExclusion name key world error value right body ->
  {before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> OccursIn step body ->
  Not (right = actionOwner (transitionAction step))
o20ExpandedActorBodyForeignOwners nameEq left right distinct body only noChild excluded step occurs same =
  case o19AttachedBodyOccurrence step (o19ObserveAttachedBody nameEq left body only) occurs of
    (_ ** (_ ** AttachedLifecycle lifecycle owned)) =>
      distinct (trans same (trans (sym (o19TransitionActorOwner step)) owned))
    (_ ** (_ ** AttachedChildInsert child component inserted)) =>
      o20NoGeneratedChildAtOccurrence right noChild step occurs left component
        (trans inserted (cong (\owner => OInsert owner (ChildOf left) component)
          (sym (trans same (cong actionOwner inserted)))))
    (_ ** (_ ** AttachedChildRetire child fiber found parent retiredAction)) =>
      excludesRightRetire excluded step occurs
        (trans retiredAction (cong ORetire (sym (trans same (cong actionOwner retiredAction)))))
    (_ ** (_ ** AttachedChildRemove child fiber found parent removedAction)) =>
      excludesRightRemove excluded step occurs
        (trans removedAction (cong ORemove (sym (trans same (cong actionOwner removedAction)))))
    (_ ** (_ ** AttachedRootInsert root component prior inserted forced)) =>
      excludesRightRootInsert excluded step occurs component
        (trans inserted (cong (\owner => OInsert owner Root component)
          (sym (trans same (cong actionOwner inserted)))))
    (_ ** (_ ** AttachedRootRetire root fiber prior bundled found parent retiredAction)) =>
      excludesRightRetire excluded step occurs
        (trans retiredAction (cong ORetire (sym (trans same (cong actionOwner retiredAction)))))
    (_ ** (_ ** AttachedRootRemove root fiber prior bundled found parent removedAction)) =>
      excludesRightRemove excluded step occurs
        (trans removedAction (cong ORemove (sym (trans same (cong actionOwner removedAction)))))

||| Physical lookup frame for an expanded body, conditional on the explicit
||| structural root/control restriction. No earlier application is assumed.
export
0 o20PhysicalLeftBlockOwnerFrameExpanded :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (leftBefore, leftStart, leftEnd, rightBefore : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (body : Transitions leftStart leftEnd) ->
  AlignedTransitions name key world error value nameEq keyEq body ->
  ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
  O20AttachedRightOwnerExclusion name key world error value right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} right (registry leftBefore) =
   lookupFiber {name} {key} {value} {world} {error} @{nameEq} right (registry rightBefore))
o20PhysicalLeftBlockOwnerFrameExpanded nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore opening body aligned only noChild excluded gap empty =
  trans (sym (systemLocalUpdateForeign nameEq right left distinct leftBefore leftStart
    (applyActionLocalUpdate nameEq keyEq (LBegin left) leftBefore leftStart LBeginTag
      (checkedActionProjects nameEq keyEq (LBegin left) leftBefore leftStart LBeginTag (beginEquation opening)))))
    (trans (o20ForeignTraceOwnerFrame nameEq keyEq right body aligned
      (o20ExpandedActorBodyForeignOwners nameEq left right distinct body only noChild excluded))
      (o20EmptyGapKeepsLookup nameEq right gap empty))

||| Expanded conditional twin of the observed earlier right Begin. The
||| extra premise is the named no-right-root/control predicate, not a
||| readiness equation, and zero-gap and generated-child checks are kept.
export
0 o20DisjointBlockObservedEarlierBeginExpandedConditional :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (rightObserved : O20BeginObservation name key world error value nameEq keyEq right rightBefore rightStart) ->
  (body : Transitions leftStart leftEnd) ->
  InstalledTrace name key world error value nameEq keyEq left body ->
  ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
  O20AttachedRightOwnerExclusion name key world error value right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted (dependencies (componentDependencies (beginObservedComponent rightObserved))) ->
    Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
o20DisjointBlockObservedEarlierBeginExpandedConditional nameEq keyEq left right distinct leftBefore leftStart leftEnd _ rightStart
  opening rightObserved body installed only noChild excluded NoTransitions empty wellFormed lastFiber lastFound disjoint =
    o20RightBeginAtEarlierObservation nameEq keyEq right leftBefore leftEnd rightStart rightObserved wellFormed
      (o20PhysicalLeftBlockOwnerFrameExpanded nameEq keyEq left right distinct leftBefore leftStart leftEnd leftEnd opening body
        (o20InstalledBodyAligned nameEq keyEq left body installed) only noChild excluded NoTransitions empty)
      (sym (o20WholeInstalledBlockResolverExpanded nameEq keyEq left (dependencies (componentDependencies (beginObservedComponent rightObserved)))
        leftBefore leftStart leftEnd opening body installed only lastFiber lastFound disjoint))
o20DisjointBlockObservedEarlierBeginExpandedConditional nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
  opening rightObserved body installed only noChild excluded (MoreTransitions step rest) Refl wellFormed lastFiber lastFound disjoint impossible

||| Expanded conditional actual-opening twin; observe the actual later
||| Begin, then consume the named owner exclusion at that exact left body.
export
0 o20DisjointBlockActualEarlierBeginExpandedConditional :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (rightOpening : BeginStep nameEq keyEq right rightBefore rightStart) ->
  (body : Transitions leftStart leftEnd) ->
  InstalledTrace name key world error value nameEq keyEq left body ->
  ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
  O20AttachedRightOwnerExclusion name key world error value right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
  ((wanted : key) -> Elem wanted (dependencies (componentDependencies (beginObservedComponent (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening)))) ->
    Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
  CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
o20DisjointBlockActualEarlierBeginExpandedConditional nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
  opening rightOpening body installed only noChild excluded gap empty wellFormed lastFiber lastFound disjoint =
    o20DisjointBlockObservedEarlierBeginExpandedConditional nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
      opening (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening)
      body installed only noChild excluded gap empty wellFormed lastFiber lastFound disjoint

||| Expanded conditional incomparable-opening twin. Declaration disjointness
||| still follows from the actual supported-path contradiction; the named
||| root/control exclusion is independent of that argument.
export
0 o20IncomparableInstalledEarlierBeginExpandedConditional :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
  (reference : SystemState name key value world error) ->
  (referenceLeft, referenceRight : Fiber name key value world error) ->
  (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
  BeginStep nameEq keyEq left leftBefore leftStart ->
  (rightOpening : BeginStep nameEq keyEq right rightBefore rightStart) ->
  (body : Transitions leftStart leftEnd) ->
  InstalledTrace name key world error value nameEq keyEq left body ->
  ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
  O20AttachedRightOwnerExclusion name key world error value right body ->
  (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
  (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
  (lastFiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
  (fiberComponent lastFiber = fiberComponent referenceLeft) ->
  (beginObservedComponent (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening) = fiberComponent referenceRight) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry reference) = Just referenceLeft) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} right (registry reference) = Just referenceRight) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} left reference = True) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} right reference = True) ->
  Not (O20SupportedPath name key world error value nameEq keyEq reference left right) ->
  CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
o20IncomparableInstalledEarlierBeginExpandedConditional nameEq keyEq left right distinct reference referenceLeft referenceRight
  leftBefore leftStart leftEnd rightBefore rightStart opening rightOpening body installed only noChild excluded gap empty wellFormed
  lastFiber lastFound leftStatic rightStatic leftFound rightFound leftSupported rightSupported noPath =
    o20DisjointBlockActualEarlierBeginExpandedConditional nameEq keyEq left right distinct leftBefore leftStart leftEnd rightBefore rightStart
      opening rightOpening body installed only noChild excluded gap empty wellFormed lastFiber lastFound
      (\wanted, needed, provided => o20IncomparableDeclarations nameEq keyEq reference left right referenceLeft referenceRight
        leftFound rightFound leftSupported rightSupported noPath wanted
        (replace {p = \component => Elem wanted (dependencies (componentDependencies component))} rightStatic needed)
        (replace {p = \component => Elem wanted (dependencies (componentProvisions component))} leftStatic provided))

||| Legacy bodies contain only lifecycle edges and child insertion. They
||| discharge the NEW structural exclusion independently of which actor is right.
export
0 o20LegacyRightOwnerExclusion :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (actor, right : name) ->
  {first, finalState : SystemState name key value world error} ->
  (body : Transitions first finalState) -> LegacyActorOnly actor body ->
  O20AttachedRightOwnerExclusion name key world error value right body
o20LegacyRightOwnerExclusion actor right NoTransitions LegacyActorEnd =
  MkO20AttachedRightOwnerExclusion
    (\step, occurs, component, same => case occurs of {})
    (\step, occurs, same => case occurs of {})
    (\step, occurs, same => case occurs of {})
o20LegacyRightOwnerExclusion actor right (MoreTransitions step rest) (LegacyActorStep _ _ lifecycle owned only) =
  MkO20AttachedRightOwnerExclusion
    (\chosen, occurs, component, same => case occurs of
      OccursHere => case trans (sym (cong isLifecycleAction same)) lifecycle of Refl impossible
      OccursLater later => excludesRightRootInsert (o20LegacyRightOwnerExclusion actor right rest only) chosen later component same)
    (\chosen, occurs, same => case occurs of
      OccursHere => case trans (sym (cong isLifecycleAction same)) lifecycle of Refl impossible
      OccursLater later => excludesRightRetire (o20LegacyRightOwnerExclusion actor right rest only) chosen later same)
    (\chosen, occurs, same => case occurs of
      OccursHere => case trans (sym (cong isLifecycleAction same)) lifecycle of Refl impossible
      OccursLater later => excludesRightRemove (o20LegacyRightOwnerExclusion actor right rest only) chosen later same)
o20LegacyRightOwnerExclusion actor right (MoreTransitions step rest) (LegacyActorYield _ _ yielded only) =
  MkO20AttachedRightOwnerExclusion
    (\chosen, occurs, component, same => case occurs of
      OccursHere => case trans (sym yielded) same of Refl impossible
      OccursLater later => excludesRightRootInsert (o20LegacyRightOwnerExclusion actor right rest only) chosen later component same)
    (\chosen, occurs, same => case occurs of
      OccursHere => case trans (sym yielded) same of Refl impossible
      OccursLater later => excludesRightRetire (o20LegacyRightOwnerExclusion actor right rest only) chosen later same)
    (\chosen, occurs, same => case occurs of
      OccursHere => case trans (sym yielded) same of Refl impossible
      OccursLater later => excludesRightRemove (o20LegacyRightOwnerExclusion actor right rest only) chosen later same)

||| OPEN R207: all FIVE expanded-production claims, TYPE ONLY. No value of
||| this record, postulate, or hole is supplied. The checked functions above
||| are legacy-restricted, as is their current RightOpeningTransport consumer.
||| Native child/root control and forcing-reason transport are NOT inferred
||| from the old two-constructor proof. Exact pre-migration types are archived
||| in O6-R207-BLOCK-RESOLVER-NEEDS.json; nameEq is explicit for today's grammar.
public export
record O20ExpandedBlockResolverObligation where
  constructor MkO20ExpandedBlockResolverObligation
  0 o20InstalledActorBodyResolverExpandedObligation :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
    {first, finalState : SystemState name key value world error} ->
    (body : Transitions first finalState) ->
    InstalledTrace name key world error value nameEq keyEq actor body ->
    ActorLifecycleOnly nameEq actor body ->
    (lastFiber : Fiber name key value world error) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
    ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
    (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
     resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry first))
  0 o20WholeInstalledBlockResolverExpandedObligation :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (deps : List key) ->
    (before, start, finalState : SystemState name key value world error) ->
    BeginStep nameEq keyEq actor before start ->
    (body : Transitions start finalState) ->
    InstalledTrace name key world error value nameEq keyEq actor body ->
    ActorLifecycleOnly nameEq actor body ->
    (lastFiber : Fiber name key value world error) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} actor (registry finalState) = Just lastFiber) ->
    ((wanted : key) -> Elem wanted deps -> Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
    (resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry finalState) =
     resolveView {name} {key} {value} {world} {error} @{nameEq} @{keyEq} deps (registry before))
  0 o20DisjointBlockObservedEarlierBeginExpandedObligation :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
    (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
    BeginStep nameEq keyEq left leftBefore leftStart ->
    (rightObserved : O20BeginObservation name key world error value nameEq keyEq right rightBefore rightStart) ->
    (body : Transitions leftStart leftEnd) ->
    InstalledTrace name key world error value nameEq keyEq left body ->
    ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
    (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
    (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
    (lastFiber : Fiber name key value world error) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
    ((wanted : key) -> Elem wanted (dependencies (componentDependencies (beginObservedComponent rightObserved))) ->
      Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
    CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
  0 o20DisjointBlockActualEarlierBeginExpandedObligation :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
    (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
    BeginStep nameEq keyEq left leftBefore leftStart ->
    (rightOpening : BeginStep nameEq keyEq right rightBefore rightStart) ->
    (body : Transitions leftStart leftEnd) ->
    InstalledTrace name key world error value nameEq keyEq left body ->
    ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
    (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
    (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
    (lastFiber : Fiber name key value world error) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
    ((wanted : key) -> Elem wanted (dependencies (componentDependencies (beginObservedComponent (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening)))) ->
      Not (Elem wanted (dependencies (componentProvisions (fiberComponent lastFiber))))) ->
    CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
  0 o20IncomparableInstalledEarlierBeginExpandedObligation :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (right = left) ->
    (reference : SystemState name key value world error) ->
    (referenceLeft, referenceRight : Fiber name key value world error) ->
    (leftBefore, leftStart, leftEnd, rightBefore, rightStart : SystemState name key value world error) ->
    BeginStep nameEq keyEq left leftBefore leftStart ->
    (rightOpening : BeginStep nameEq keyEq right rightBefore rightStart) ->
    (body : Transitions leftStart leftEnd) ->
    InstalledTrace name key world error value nameEq keyEq left body ->
    ActorLifecycleOnly nameEq left body -> NoGeneratedChild right body ->
    (gap : Transitions leftEnd rightBefore) -> ZeroGapPending gap ->
    (registryWellFormed {name} {key} {value} {world} {error} @{nameEq} @{keyEq} leftBefore = True) ->
    (lastFiber : Fiber name key value world error) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry leftEnd) = Just lastFiber) ->
    (fiberComponent lastFiber = fiberComponent referenceLeft) ->
    (beginObservedComponent (o20ObserveActualBegin nameEq keyEq right rightBefore rightStart rightOpening) = fiberComponent referenceRight) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} left (registry reference) = Just referenceLeft) ->
    (lookupFiber {name} {key} {value} {world} {error} @{nameEq} right (registry reference) = Just referenceRight) ->
    (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} left reference = True) ->
    (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} right reference = True) ->
    Not (O20SupportedPath name key world error value nameEq keyEq reference left right) ->
    CheckedEarlyApplication name key world error value nameEq keyEq leftBefore (LBegin right) LBeginTag
