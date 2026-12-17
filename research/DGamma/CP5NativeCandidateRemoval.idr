module DGamma.CP5NativeCandidateRemoval

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedDeletedOrchestration
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R24EmptyScanStampOwner
import DGamma.CP5R216NativeRelease
import DGamma.CP5R216OriginalRelease
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 memberAfter : {a : Type} -> {x : a} -> (prior : List a) -> {later : List a} -> Elem x later -> Elem x (prior ++ later)
memberAfter [] found = found
memberAfter (_ :: prior) found = There (memberAfter prior found)

private
0 rootRemovalMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  (actor : name) -> (hit : LocatedActionOccurrence (ORemove actor) tape) ->
  (fiber : Fiber name key value world error) -> lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just fiber ->
  fiberParent fiber = Root -> Elem (ORemove actor) (rootProjection ne tape)
rootRemovalMember ne actor (MkLocatedActionOccurrence before afterState earlier edge later actionExact split) fiber found root =
  replace {p = \run => Elem (ORemove actor) (rootProjection ne run)} split
    (rewrite rootProjectionAppend ne earlier (MoreTransitions edge later) in memberAfter (rootProjection ne earlier) headMember)
  where
    0 flag : rootCommand ne before (transitionAction edge) = True
    flag = rewrite actionExact in rewrite found in rewrite root in Refl

    0 headMember : Elem (ORemove actor) (rootProjection ne (MoreTransitions edge later))
    headMember = rewrite flag in rewrite actionExact in Here

private
0 locateOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {action : Action name key value world error} -> ActionOccurs action tape -> LocatedActionOccurrence action tape
locateOccurrence (ActionOccursHere step rest exact) = MkLocatedActionOccurrence _ _ NoTransitions step rest exact Refl
locateOccurrence {name} {key} {world} {error} {value} {action} (ActionOccursLater step rest later) =
  currentBirthPrependLocation name key world error value step rest action (locateOccurrence later)

private
0 generatedActionStamp : {name, key, world, error : Type} -> {value : key -> Type} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  {actor, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration actor parent component tape) ->
  locatedRegistrationGeneration (generatedRegistrationActionOccurrence birth) = registrationGeneration birth
generatedActionStamp (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

||| Lift an order-free control direction to actual raw removal occurrences.
||| The raw image of a generated removal is determined by its authenticated
||| birth, never by a guess about a final registry. External removals stay in
||| the exact root-input projection, including transient root lifetimes.
export
0 candidateRemovalPeer :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  AlignedTransitions name key world error value ne ke left -> bindings (registry initial) = [] ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  rootProjection ne left = rootProjection ne right ->
  (raw : name -> name) -> (move : RegistrationGeneration name -> RegistrationGeneration name) ->
  (0 fixedRoot : (actor : name) -> (component : Component key value world error) ->
    LocatedActionOccurrence (OInsert actor Root component) left -> raw actor = actor) ->
  (0 stampOwner : (actor : name) -> (parent : Parent name) -> (component : Component key value world error) ->
    (born : LocatedActionOccurrence (OInsert actor parent component) left) -> generationName (move (locatedRegistrationGeneration born)) = raw actor) ->
  (0 peer : (source : LocatedGeneratedOrchestration name key world error value ne left) ->
    (target : LocatedGeneratedOrchestration name key world error value ne right **
      (generatedRemoval target = generatedRemoval source, move (generatedCurrent source) = generatedCurrent target))) ->
  (actor : name) -> LocatedActionOccurrence (ORemove actor) left -> LocatedActionOccurrence (ORemove (raw actor)) right
candidateRemovalPeer {name} {key} {world} {error} {value} ne ke left right aligned empty unique roots raw move fixedRoot stampOwner peer actor hit =
  case locatedRemoveSource ne ke left aligned actor hit of
    MkRemoveSourceView cell found _ _ => atParent cell found (fiberParent cell) Refl
  where
    0 atRoot : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just cell ->
      fiberParent cell = Root -> LocatedActionOccurrence (ORemove (raw actor)) right
    atRoot cell found parent = replace {p = \owner => LocatedActionOccurrence (ORemove owner) right} (sym holds)
      (locateOccurrence (rootProjectionOccurs ne right
        (replace {p = Elem (ORemove actor)} roots (rootRemovalMember ne actor hit cell found parent))))
      where
        0 born : LocatedActionOccurrence (OInsert actor Root (fiberComponent cell)) left
        born = replace {p = \beforeParent => LocatedActionOccurrence (OInsert actor beforeParent (fiberComponent cell)) left} parent
          (rawMetadataBirthAtPrefix name key world error value ne ke left (beforeActionOccurrence hit)
            (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit)) (actionOccurrenceDecomposition hit)
            (alignedBeforePhysicalHit hit aligned) empty actor cell found)

        0 holds : raw actor = actor
        holds = fixedRoot actor (fiberComponent cell) born

    0 mappedRemoval : (source : LocatedGeneratedOrchestration name key world error value ne left) ->
      generatedRemoval source = True -> generatedActor source = actor -> LocatedActionOccurrence (ORemove (raw actor)) right
    mappedRemoval source removal owner = case generatedControlBirth ne ke left aligned empty unique source of
      (birth ** stamped) => case peer source of
        (target ** (sameKind, moved)) => case packetRemoveOccurrence target (trans sameKind removal) of
          (targetHit ** _) => replace {p = \who => LocatedActionOccurrence (ORemove who) right}
            (trans (sym (l3r24EmptyScanStampOwner (generatedScan target) (generatedActor target) (generatedCurrent target) (generatedCurrentExact target)))
              (trans (cong generationName (sym moved))
                (trans (cong (generationName . move) (sym (trans (generatedActionStamp birth) stamped)))
                  (trans (stampOwner (generatedActor source) (ChildOf (generatedParent source)) (fiberComponent (generatedFiber source))
                    (generatedRegistrationActionOccurrence birth)) (cong raw owner))))) targetHit

    0 atParent : (cell : Fiber name key value world error) -> lookupFiber @{ne} actor (registry (actionBeforeState hit)) = Just cell ->
      (parent : Parent name) -> fiberParent cell = parent -> LocatedActionOccurrence (ORemove (raw actor)) right
    atParent cell found Root root = atRoot cell found root
    atParent cell found (ChildOf parent) child = case releasePacketFromSource ne ke left aligned empty actor parent cell hit found child of
      (source ** (kind, owner, _)) => mappedRemoval source kind owner
