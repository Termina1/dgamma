module DGamma.CP5O20OrientedPermutationSpike

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O20LinearExtensionSpike
import DGamma.CP5O20SafeBlockSelectionSpike
import DGamma.CP5O20SupportedReferenceSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| List-level transpositions in the proof of Theorem 73(2). Every step
||| repairs a strict inversion against the SAME goal. This type carries no
||| operational applicability or endpoint claim.
public export
data GoalDirectedPermutation : (name : Type) -> (goal : List name) ->
  (source, target : List name) -> Type where
  GoalDirectedDone : {name : Type} -> {goal, order : List name} ->
    GoalDirectedPermutation name goal order order
  GoalDirectedStep : {name : Type} -> {goal, source, middle, target : List name} ->
    (swap : AdjacentActorOrderSwap name source middle) ->
    (0 oriented : BeforeIn (actorRight swap) (actorLeft swap) goal) ->
    GoalDirectedPermutation name goal middle target ->
    GoalDirectedPermutation name goal source target

0 underFixedActor : {name : Type} -> {goal, source, target : List name} ->
  (head : name) -> GoalDirectedPermutation name goal source target ->
  GoalDirectedPermutation name goal (head :: source) (head :: target)
underFixedActor head GoalDirectedDone = GoalDirectedDone
underFixedActor head (GoalDirectedStep
  (MkAdjacentActorOrderSwap front left right back before after distinct) oriented tail) =
    GoalDirectedStep
      (MkAdjacentActorOrderSwap (head :: front) left right back
        (cong (head ::) before) (cong (head ::) after) distinct)
      oriented (underFixedActor head tail)

0 appendGoalDirected : {name : Type} -> {goal, source, middle, target : List name} ->
  GoalDirectedPermutation name goal source middle -> GoalDirectedPermutation name goal middle target ->
  GoalDirectedPermutation name goal source target
appendGoalDirected GoalDirectedDone tail = tail
appendGoalDirected (GoalDirectedStep swap oriented rest) tail =
  GoalDirectedStep swap oriented (appendGoalDirected rest tail)

0 bubbleGoalHead : {name : Type} -> {goal : List name} ->
  (selected : name) -> (source : List name) -> (pos : Elem selected source) ->
  UniqueKeys source ->
  ((earlier : name) -> BeforeIn earlier selected source -> BeforeIn selected earlier goal) ->
  GoalDirectedPermutation name goal source (selected :: dropElem source pos)
bubbleGoalHead selected (_ :: _) Here unique inverted = GoalDirectedDone
bubbleGoalHead selected (head :: rest) (There pos) (UniqueCons absent unique) inverted =
  appendGoalDirected (underFixedActor head
    (bubbleGoalHead selected rest pos unique (\earlier, order => inverted earlier (BeforeThere order))))
    (GoalDirectedStep
      (MkAdjacentActorOrderSwap [] head selected (dropElem rest pos) Refl Refl
        (\same => absent (replace {p = \actor => Elem actor rest} (sym same) pos)))
      (inverted head (BeforeHere pos)) GoalDirectedDone)

0 dropMemberOrigin : {name : Type} -> {x, y : name} -> (source : List name) ->
  (pos : Elem x source) -> Elem y (dropElem source pos) -> Elem y source
dropMemberOrigin (_ :: _) Here member = There member
dropMemberOrigin (_ :: _) (There _) Here = Here
dropMemberOrigin (_ :: rest) (There pos) (There member) = There (dropMemberOrigin rest pos member)

0 dropActorUnique : {name : Type} -> {x : name} -> (source : List name) ->
  (pos : Elem x source) -> UniqueKeys source -> UniqueKeys (dropElem source pos)
dropActorUnique (_ :: _) Here (UniqueCons absent unique) = unique
dropActorUnique (_ :: rest) (There pos) (UniqueCons absent unique) =
  UniqueCons (\member => absent (dropMemberOrigin rest pos member)) (dropActorUnique rest pos unique)

0 droppedActorAbsent : {name : Type} -> {x : name} -> (source : List name) ->
  (pos : Elem x source) -> UniqueKeys source -> Not (Elem x (dropElem source pos))
droppedActorAbsent (_ :: _) Here (UniqueCons absent _) member = absent member
droppedActorAbsent (_ :: _) (There pos) (UniqueCons absent _) Here = absent pos
droppedActorAbsent (_ :: rest) (There pos) (UniqueCons _ unique) (There member) =
  droppedActorAbsent rest pos unique member

0 otherActorAfterDrop : {name : Type} -> {x, y : name} -> (source : List name) ->
  (pos : Elem x source) -> Not (y = x) -> Elem y source -> Elem y (dropElem source pos)
otherActorAfterDrop (_ :: _) Here different Here = void (different Refl)
otherActorAfterDrop (_ :: _) Here different (There member) = member
otherActorAfterDrop (_ :: _) (There _) different Here = Here
otherActorAfterDrop (_ :: rest) (There pos) different (There member) =
  There (otherActorAfterDrop rest pos different member)

0 headBeforeMember : {name : Type} -> {head, actor : name} -> {rest : List name} ->
  Not (actor = head) -> Elem actor (head :: rest) -> BeforeIn head actor (head :: rest)
headBeforeMember different Here = void (different Refl)
headBeforeMember different (There member) = BeforeHere member

||| Select the goal head in the source and bubble it across precisely its
||| predecessors, all inverted against that head in the goal. The recursive
||| call is on the goal tail; bubbling is on the occurrence in the source.
export
0 selectOrientedPermutation : {name : Type} -> (nameEq : DecEq name) ->
  {goal : List name} -> (source, target : List name) ->
  UniqueKeys source -> UniqueKeys target ->
  ((actor : name) -> Elem actor source -> Elem actor target) ->
  ((actor : name) -> Elem actor target -> Elem actor source) ->
  ({earlier, later : name} -> BeforeIn earlier later target -> BeforeIn earlier later goal) ->
  GoalDirectedPermutation name goal source target
selectOrientedPermutation nameEq [] [] sourceUnique targetUnique to from inGoal = GoalDirectedDone
selectOrientedPermutation nameEq (actor :: rest) [] sourceUnique targetUnique to from inGoal =
  void (absurd (to actor Here))
selectOrientedPermutation nameEq source (head :: rest) sourceUnique (UniqueCons absent unique) to from inGoal =
  appendGoalDirected
    (bubbleGoalHead head source (from head Here) sourceUnique
      (\earlier, order => inGoal (headBeforeMember
        (\same => case same of Refl => o20BeforeAsymmetric sourceUnique order order)
        (to earlier (fst (o20BeforeMembers order))))))
    (underFixedActor head (selectOrientedPermutation nameEq (dropElem source (from head Here)) rest
      (dropActorUnique source (from head Here) sourceUnique) unique
      (\actor, member => case to actor (dropMemberOrigin source (from head Here) member) of
        Here => void (droppedActorAbsent source (from head Here) sourceUnique member)
        There later => later)
      (\actor, member => otherActorAfterDrop source (from head Here)
        (\same => absent (replace {p = \point => Elem point rest} same member)) (from actor (There member)))
      (\ordered => inGoal (BeforeThere {other = head} ordered))))

||| Recover semantic incomparability from the COMMON supported reference.
||| Left-before-right at this order refutes a right-to-left support path;
||| right-before-left at the fixed goal refutes a left-to-right support path.
export
0 supportedInversionIncomparable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {reference : SystemState name key value world error} ->
  {source, middle, goal : List name} ->
  (swap : AdjacentActorOrderSwap name source middle) ->
  (orders : O20SupportedReferenceOrders name key world error value nameEq keyEq reference source goal) ->
  BeforeIn (actorRight swap) (actorLeft swap) goal ->
  (Not (O20SupportedPath name key world error value nameEq keyEq reference (actorLeft swap) (actorRight swap)),
   Not (O20SupportedPath name key world error value nameEq keyEq reference (actorRight swap) (actorLeft swap)))
supportedInversionIncomparable swap orders reversed =
  case o20ChosenActorFacts swap of
    (leftIn, rightIn, before) =>
      (\path => o20BeforeAsymmetric (referenceGoalUnique orders) reversed
        (referenceGoalOrdered orders (actorLeft swap) (actorRight swap) path
          (referenceMembersForward orders (actorLeft swap) leftIn)
          (referenceMembersForward orders (actorRight swap) rightIn)),
       \path => o20BeforeAsymmetric (referenceSourceUnique orders) before
         (referenceSourceOrdered orders (actorRight swap) (actorLeft swap) path rightIn leftIn))

||| A finite transposition path with one semantic licence per selected pair.
||| The relation is independent of syntax and does not assert native replay.
public export
data LicensedActorPermutation : (name : Type) -> (name -> name -> Type) ->
  (source, target : List name) -> Type where
  LicensedActorDone : {name : Type} -> {licence : name -> name -> Type} -> {order : List name} ->
    LicensedActorPermutation name licence order order
  LicensedActorStep : {name : Type} -> {licence : name -> name -> Type} ->
    {source, middle, target : List name} ->
    (swap : AdjacentActorOrderSwap name source middle) ->
    (0 allowed : licence (actorLeft swap) (actorRight swap)) ->
    LicensedActorPermutation name licence middle target ->
    LicensedActorPermutation name licence source target

public export
0 SupportedIncomparable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  SystemState name key value world error -> name -> name -> Type
SupportedIncomparable {name} {key} {world} {error} {value} nameEq keyEq reference left right =
  (Not (O20SupportedPath name key world error value nameEq keyEq reference left right),
   Not (O20SupportedPath name key world error value nameEq keyEq reference right left))

0 licenseSupportedPermutation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {reference : SystemState name key value world error} ->
  {source, target, goal : List name} ->
  O20SupportedReferenceOrders name key world error value nameEq keyEq reference source goal ->
  GoalDirectedPermutation name goal source target ->
  LicensedActorPermutation name (SupportedIncomparable nameEq keyEq reference) source target
licenseSupportedPermutation orders GoalDirectedDone = LicensedActorDone
licenseSupportedPermutation orders (GoalDirectedStep swap reversed rest) =
  LicensedActorStep swap (supportedInversionIncomparable swap orders reversed)
    (licenseSupportedPermutation (o20SwapSupportedReference swap orders reversed) rest)

||| Thm 73(2), proof lines 2363–2365: select the incomparable transpositions
||| of the two supported enumerations. Incomparability is in the common
||| supported subrelation, not in paths through withdrawn intermediates.
||| The next obligation is to realize these list swaps on native traces.
export
0 selectSupportedCanonicalPermutation :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  (left : Transitions initial leftFinal) -> (right : Transitions initial rightFinal) ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (leftCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rightCapital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (0 leftUnique : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 rightUnique : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule leftCapital) (canonicalSchedule rightCapital) ->
  LicensedActorPermutation name (SupportedIncomparable nameEq keyEq leftFinal)
    (supportOrder (canonicalSchedule leftCapital))
    (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rightCapital)))
selectSupportedCanonicalPermutation nameEq keyEq protocol left right inputs leftCapital rightCapital leftUnique rightUnique matching =
  choose (o20AcceptedSupportedReference nameEq keyEq protocol left right inputs leftCapital rightCapital leftUnique rightUnique matching)
  where
    0 choose : {source, goal : List name} ->
      O20SupportedReferenceOrders name key world error value nameEq keyEq leftFinal source goal ->
      LicensedActorPermutation name (SupportedIncomparable nameEq keyEq leftFinal) source goal
    choose {source} {goal} orders =
      licenseSupportedPermutation orders
        (selectOrientedPermutation nameEq source goal
          (referenceSourceUnique orders) (referenceGoalUnique orders)
          (referenceMembersForward orders) (referenceMembersBackward orders) (\ordered => ordered))
