module DGamma.CP5NativeCandidateChronology

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalGuardLinearization
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5L3R22LocateCutBirth
import DGamma.CP5L3R22LocateRetainedCut
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5NativeCandidatePositions
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5O20GlobalActivationHistorySpike
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The precedence claim at two roster IDs is about their actual physical
||| positions in any word accepted by native chronology.
export
0 edgeForcesPhysicalOrder :
  {edge : Nat -> Nat -> Bool} -> {word : List Nat} -> Chronology edge word ->
  (left, right : Nat) -> {x, y : Nat} -> idAtSite word left = Just x -> idAtSite word right = Just y ->
  edge x y = True -> LT left right
edgeForcesPhysicalOrder ChronologyEnd left right Refl _ _ impossible
edgeForcesPhysicalOrder (ChronologyStep {first} {later} ready tail) Z Z Refl Refl edge =
  void (absurd (trans (sym (ready first Here)) edge))
edgeForcesPhysicalOrder (ChronologyStep ready tail) Z (S right) _ _ _ = LTESucc LTEZero
edgeForcesPhysicalOrder (ChronologyStep {first} {later} ready tail) (S left) Z read Refl edge =
  void (absurd (trans (sym (ready _ (There (readIDMember later left read)))) edge))
edgeForcesPhysicalOrder (ChronologyStep ready tail) (S left) (S right) atL atR edge =
  LTESucc (edgeForcesPhysicalOrder tail left right atL atR edge)

||| When a pair of IDs is edge-comparable, any two admitted words have
||| the same relative order on that pair. No constraint is imposed on
||| unrelated key releases, root/lifecycle interleavings, or other pairs.
export
0 admittedComparableOrder :
  {edge : Nat -> Nat -> Bool} -> {wordL, wordR : List Nat} -> Chronology edge wordL -> Chronology edge wordR ->
  (a, b, c, d : Nat) -> {x, y : Nat} -> idAtSite wordL a = Just x -> idAtSite wordL b = Just y ->
  idAtSite wordR c = Just x -> idAtSite wordR d = Just y ->
  Either (edge x y = True) (edge y x = True) -> LT a b -> LT c d
admittedComparableOrder topoL topoR a b c d leftA leftB rightA rightB (Left forward) _ =
  edgeForcesPhysicalOrder topoR c d rightA rightB forward
admittedComparableOrder topoL topoR a b c d leftA leftB rightA rightB (Right backward) chronological =
  void (LTImpliesNotGTE chronological (lteSuccLeft (edgeForcesPhysicalOrder topoL b a leftB leftA backward)))
||| The precedence graph compares distinct generated-birth IDs with the
||| same registering parent. Labels need not decide component equality.
public export
0 BirthIDComparability :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (Nat -> Nat -> Bool) -> (Nat -> Action name key value world error) -> List Nat -> Type
BirthIDComparability edge label ids =
  (x, y : Nat) -> Elem x ids -> Elem y ids -> Not (x = y) ->
  (first, second, parent : name) -> (a, b : Component key value world error) ->
  label x = OInsert first (ChildOf parent) a -> label y = OInsert second (ChildOf parent) b ->
  Either (edge x y = True) (edge y x = True)

private
0 generatedActionOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  locatedActionOrdinal (generatedRegistrationActionOccurrence birth) = registrationOrdinal birth
generatedActionOrdinal (MkLocatedGeneratedRegistration _ _ _ _ _ _ _) = Refl

private
0 retainedEventID :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> CanonicalWord ne ke (map label ids) tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (event : RegistrationEvent name key world error value) -> Elem event events ->
  (id : Nat ** (idAtSite ids (birthSite event) = Just id, Elem id ids,
    label id = OInsert (eventChild event) (ChildOf (eventParent event)) (eventComponent event)))
retainedEventID label ids word scan event member = case l3r22LocateCutBirth (l3r22LocateRetainedCut scan event member) of
  (birth ** (stamped, _)) => case nativeIDOfOccurrence label ids word (generatedRegistrationActionOccurrence birth) of
    (id ** (site, inWord, action)) => (id ** (trans (cong (idAtSite ids) (trans (cong generationBirthOrdinal stamped)
      (sym (generatedActionOrdinal birth)))) site, inWord, action))

private
0 parentOrderDirection :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, end : SystemState name key value world error} -> {tape : Transitions initial end} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (label : Nat -> Action name key value world error) -> (sourceIDs, targetIDs : List Nat) -> CanonicalWord ne ke (map label sourceIDs) tape ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex tape index events ->
  (mapSite : Nat -> Nat) -> ((site, id : Nat) -> idAtSite sourceIDs site = Just id -> idAtSite targetIDs (mapSite site) = Just id) ->
  {edge : Nat -> Nat -> Bool} -> Chronology edge sourceIDs -> Chronology edge targetIDs -> UniqueKeys sourceIDs ->
  BirthIDComparability edge label sourceIDs -> CandidateParentOrder mapSite events
parentOrderDirection {name} {key} {world} {error} {value} label sourceIDs targetIDs word scan mapSite slots topoL topoR distinct compare
    before afterState beforeIn afterIn sameParent earlier =
  case retainedEventID label sourceIDs word scan before beforeIn of
    (a ** (siteA, foundA, actionA)) => case retainedEventID label sourceIDs word scan afterState afterIn of
      (b ** (siteB, foundB, actionB)) => admittedComparableOrder topoL topoR (birthSite before) (birthSite afterState)
        (mapSite (birthSite before)) (mapSite (birthSite afterState)) siteA siteB
        (slots (birthSite before) a siteA) (slots (birthSite afterState) b siteB)
        (compare a b foundA foundB (different a b siteA siteB) (eventChild before) (eventChild afterState) (eventParent before)
          (eventComponent before) (eventComponent afterState) actionA
          (trans actionB (cong (\owner => OInsert (eventChild afterState) (ChildOf owner) (eventComponent afterState)) (sym sameParent)))) earlier
  where
    0 different : (a, b : Nat) -> idAtSite sourceIDs (birthSite before) = Just a -> idAtSite sourceIDs (birthSite afterState) = Just b -> Not (a = b)
    different a a siteA siteB Refl = succNotLTEpred (replace {p = LTE (S (generationBirthOrdinal (eventChildGeneration before)))}
      (sym (sameIDSite sourceIDs distinct (generationBirthOrdinal (eventChildGeneration before))
        (generationBirthOrdinal (eventChildGeneration afterState)) siteA siteB)) earlier)

||| Any two admitted common words preserve the native order of child
||| births at the same parent if that slot class is totally constrained.
export
0 candidateParentOrderFromChronology :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} -> {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (ids : NativeCandidateIDs ne ke left right) -> {edge : Nat -> Nat -> Bool} ->
  Chronology edge (ownedIDsL ids) -> Chronology edge (ownedIDsR ids) -> BirthIDComparability edge (sharedLabel ids) (ownedIDsL ids) ->
  {indexL, indexR : RegistrationIndexState name} -> {eventsL, eventsR : List (RegistrationEvent name key world error value)} ->
  O20NativeActivationScan ne 0 emptyRegistrationIndex left indexL eventsL -> O20NativeActivationScan ne 0 emptyRegistrationIndex right indexR eventsR ->
  (CandidateParentOrder (renameForward (literalSiteMap (literalSiteReplayFromIDs ids))) eventsL,
   CandidateParentOrder (renameBackward (literalSiteMap (literalSiteReplayFromIDs ids))) eventsR)
candidateParentOrderFromChronology {name} {key} {world} {error} {value} ids {edge} topoL topoR compare scanL scanR =
  (parentOrderDirection (sharedLabel ids) (ownedIDsL ids) (ownedIDsR ids) (physicalWordL ids) scanL
    (renameForward (literalSiteMap (literalSiteReplayFromIDs ids))) slotL topoL topoR (distinctIDsL ids) compare,
   parentOrderDirection (sharedLabel ids) (ownedIDsR ids) (ownedIDsL ids) (physicalWordR ids) scanR
    (renameBackward (literalSiteMap (literalSiteReplayFromIDs ids))) slotR topoR topoL (distinctIDsR ids) compareBack)
  where
    0 slotL : (site, id : Nat) -> idAtSite (ownedIDsL ids) site = Just id ->
      idAtSite (ownedIDsR ids) (renameForward (literalSiteMap (literalSiteReplayFromIDs ids)) site) = Just id
    slotL site id atL = case selectIDSite (ownedIDsR ids) (leftIDsInRight ids id (readIDMember (ownedIDsL ids) site atL)) of
      (peer ** atR) => trans (cong (idAtSite (ownedIDsR ids)) (literalSiteReplayMapsIDs ids site peer id atL atR)) atR

    0 slotR : (site, id : Nat) -> idAtSite (ownedIDsR ids) site = Just id ->
      idAtSite (ownedIDsL ids) (renameBackward (literalSiteMap (literalSiteReplayFromIDs ids)) site) = Just id
    slotR site id atR = case selectIDSite (ownedIDsL ids) (rightIDsInLeft ids id (readIDMember (ownedIDsR ids) site atR)) of
      (peer ** atL) => trans (cong (idAtSite (ownedIDsL ids))
        (trans (cong (renameBackward (literalSiteMap (literalSiteReplayFromIDs ids))) (sym (literalSiteReplayMapsIDs ids peer site id atL atR)))
          (renameLeftInverse (literalSiteMap (literalSiteReplayFromIDs ids)) peer))) atL

    0 compareBack : BirthIDComparability edge (sharedLabel ids) (ownedIDsR ids)
    compareBack x y foundX foundY apart first second parent a b exactX exactY =
      compare x y (rightIDsInLeft ids x foundX) (rightIDsInLeft ids y foundY) apart first second parent a b exactX exactY
