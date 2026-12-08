module DGamma.CP5O19StableMappedOrderSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact restricted premise needed by list alignment, stated as an OPEN
||| intermediate producer target, not a new paper or CrossTrace hypothesis.
||| The mark is the LEFT actual capital's native block mark on both sides.
public export
0 LeftBearingTargetOrder : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  (same : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) -> Type
LeftBearingTargetOrder same lhs rhs =
  bearingOrder (nativeBlockMarked (supportOrder (canonicalSchedule lhs))
    (decomposedBlock (canonicalActorBlockDecomposition lhs))) (supportOrder (canonicalSchedule lhs)) =
  bearingOrder (nativeBlockMarked (supportOrder (canonicalSchedule lhs))
    (decomposedBlock (canonicalActorBlockDecomposition lhs)))
    (map (renameBackward (currentNameBijection (endpointRenaming same))) (supportOrder (canonicalSchedule rhs)))

0 stableMapPreimage : {a, b : Type} -> (f : a -> b) -> (xs : List a) -> {y : b} ->
  Elem y (map f xs) -> (x : a ** (Elem x xs, f x = y))
stableMapPreimage f [] present = absurd present
stableMapPreimage f (x :: xs) Here = (x ** (Here, Refl))
stableMapPreimage f (x :: xs) (There later) = case stableMapPreimage f xs later of
  (original ** (whereIn, same)) => (original ** (There whereIn, same))

||| The current accepted matching proves carrier equality after unrenaming,
||| not an order relation or equality of canonical block ownership.
export
0 stableMappedCarriers : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  (renaming : NameBijection name) ->
  (lhs : CanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : CanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right renaming lhs rhs ->
  (((actor : name) -> Elem actor (supportOrder lhs) -> Elem actor (map (renameBackward renaming) (supportOrder rhs))),
   ((actor : name) -> Elem actor (map (renameBackward renaming) (supportOrder rhs)) -> Elem actor (supportOrder lhs)))
stableMappedCarriers renaming lhs rhs matching =
  (\actor, member => replace {p = \n => Elem n (map (renameBackward renaming) (supportOrder rhs))}
    (renameLeftInverse renaming actor) (elemMap (renameBackward renaming) (leftSupportMapped matching actor member)),
   \actor, member => case stableMapPreimage (renameBackward renaming) (supportOrder rhs) member of
     (rightActor ** (whereIn, same)) => replace {p = \n => Elem n (supportOrder lhs)}
       same (rightSupportMapped matching rightActor whereIn))

0 strictOrdinalSelfImpossible : (point : Nat) -> Not (LT point point)
strictOrdinalSelfImpossible Z (LTESucc prf) impossible
strictOrdinalSelfImpossible (S point) (LTESucc earlier) = strictOrdinalSelfImpossible point earlier

||| Restricted structural sufficiency: ordering the same roster by the same
||| actual anchor ordinals forces order equality. Does not invent a name Ord
||| and does not derive right-anchor monotonicity from support membership.
export
0 commonAnchorsDetermineOrder : {a : Type} -> (idEq : DecEq a) -> (anchor : a -> Nat) ->
  (xs, ys : List a) ->
  ((item : a) -> Elem item xs -> Elem item ys) -> ((item : a) -> Elem item ys -> Elem item xs) ->
  ((earlier, later : a) -> BeforeIn earlier later xs -> LT (anchor earlier) (anchor later)) ->
  ((earlier, later : a) -> BeforeIn earlier later ys -> LT (anchor earlier) (anchor later)) -> xs = ys
commonAnchorsDetermineOrder idEq anchor [] [] to from leftOrder rightOrder = Refl
commonAnchorsDetermineOrder idEq anchor [] (y :: ys) to from leftOrder rightOrder = void (absurd (from y Here))
commonAnchorsDetermineOrder idEq anchor (x :: xs) [] to from leftOrder rightOrder = void (absurd (to x Here))
commonAnchorsDetermineOrder idEq anchor (x :: xs) (y :: ys) to from leftOrder rightOrder =
  case decEq @{idEq} x y of
    Yes Refl => cong (x ::) (commonAnchorsDetermineOrder idEq anchor xs ys
      (\item, pos => case to item (There pos) of
        Here => void (strictOrdinalSelfImpossible (anchor x) (leftOrder x x (BeforeHere pos)))
        There tail => tail)
      (\item, pos => case from item (There pos) of
        Here => void (strictOrdinalSelfImpossible (anchor x) (rightOrder x x (BeforeHere pos)))
        There tail => tail)
      (\earlier, later, before => leftOrder earlier later (BeforeThere before))
      (\earlier, later, before => rightOrder earlier later (BeforeThere before)))
    No different => case (to x Here, from y Here) of
      (Here, _) => void (different Refl)
      (_, Here) => void (different Refl)
      (There xin, There yin) => void (strictOrdinalSelfImpossible (anchor x)
        (transitive (leftOrder x y (BeforeHere yin)) (lteSuccLeft (rightOrder y x (BeforeHere xin)))))

0 bearingMembershipTrue : {a : Type} -> {x : a} -> (marked : a -> Bool) -> (xs : List a) ->
  Elem x (bearingOrder marked xs) -> marked x = True
bearingMembershipTrue marked [] present = absurd present
bearingMembershipTrue {x} marked (y :: ys) present = case markCases (marked y) of
  Left free => bearingMembershipTrue marked ys (replace {p = Elem x} (bearingConsFree marked y ys free) present)
  Right root => case replace {p = Elem x} (bearingConsMarked marked y ys root) present of
    Here => root
    There later => bearingMembershipTrue marked ys later

0 bearingMemberProjects : {a : Type} -> {x : a} -> (marked : a -> Bool) -> (xs : List a) ->
  marked x = True -> Elem x xs -> Elem x (bearingOrder marked xs)
bearingMemberProjects {x} marked (_ :: ys) root Here =
  replace {p = Elem x} (sym (bearingConsMarked marked x ys root)) Here
bearingMemberProjects {x} marked (y :: ys) root (There later) = case markCases (marked y) of
  Left free => replace {p = Elem x} (sym (bearingConsFree marked y ys free))
    (bearingMemberProjects marked ys root later)
  Right bearing => replace {p = Elem x} (sym (bearingConsMarked marked y ys bearing))
    (There (bearingMemberProjects marked ys root later))

export
0 leftMarkedOrderFromAnchors : {a : Type} -> (idEq : DecEq a) -> (marked : a -> Bool) ->
  (anchor : a -> Nat) -> (xs, ys : List a) ->
  ((item : a) -> Elem item xs -> Elem item ys) -> ((item : a) -> Elem item ys -> Elem item xs) ->
  ((earlier, later : a) -> BeforeIn earlier later (bearingOrder marked xs) -> LT (anchor earlier) (anchor later)) ->
  ((earlier, later : a) -> BeforeIn earlier later (bearingOrder marked ys) -> LT (anchor earlier) (anchor later)) ->
  bearingOrder marked xs = bearingOrder marked ys
leftMarkedOrderFromAnchors idEq marked anchor xs ys to from earlierLeft earlierRight =
  commonAnchorsDetermineOrder idEq anchor (bearingOrder marked xs) (bearingOrder marked ys)
    (\item, pos => bearingMemberProjects marked ys (bearingMembershipTrue marked xs pos) (to item (bearingMemberSource marked xs pos)))
    (\item, pos => bearingMemberProjects marked xs (bearingMembershipTrue marked ys pos) (from item (bearingMemberSource marked ys pos)))
    earlierLeft earlierRight

||| Restricted direction with the actual capital+rename telescope. The
||| right test orders the LEFT-marked IDs, not the right block tags. Neither
||| of these anchor-order proof inputs has been derived in full from X04.
export
0 canonicalLeftBearingOrderUnderAnchors : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  (same : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming same)) (canonicalSchedule lhs) (canonicalSchedule rhs) ->
  (anchor : name -> Nat) ->
  ((a, b : name) -> BeforeIn a b (bearingOrder (nativeBlockMarked (supportOrder (canonicalSchedule lhs))
    (decomposedBlock (canonicalActorBlockDecomposition lhs))) (supportOrder (canonicalSchedule lhs))) -> LT (anchor a) (anchor b)) ->
  ((a, b : name) -> BeforeIn a b (bearingOrder (nativeBlockMarked (supportOrder (canonicalSchedule lhs))
    (decomposedBlock (canonicalActorBlockDecomposition lhs)))
    (map (renameBackward (currentNameBijection (endpointRenaming same))) (supportOrder (canonicalSchedule rhs)))) -> LT (anchor a) (anchor b)) ->
  LeftBearingTargetOrder same lhs rhs
canonicalLeftBearingOrderUnderAnchors {nameEq} same lhs rhs matching anchor leftOrdered rightOrdered =
  case stableMappedCarriers (currentNameBijection (endpointRenaming same)) (canonicalSchedule lhs) (canonicalSchedule rhs) matching of
    (to, from) => leftMarkedOrderFromAnchors nameEq
      (nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)))
      anchor (supportOrder (canonicalSchedule lhs))
      (map (renameBackward (currentNameBijection (endpointRenaming same))) (supportOrder (canonicalSchedule rhs)))
      to from leftOrdered rightOrdered

||| A nonempty tail from the empty bundle history must start with a key-
||| forced Root Insert, and owns the real ChildOf(owner) Remove in its core.
||| This does NOT yet turn that release into a matched ORIGINAL A9 event.
export
0 firstForcedHeadOwnedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, coreEnd, before, middle, last : SystemState name key value world error} ->
  {core : Transitions first coreEnd} -> {step : Transition before middle} -> {rest : Transitions middle last} ->
  OrderedForcedRootBundle nameEq owner core [] (MoreTransitions step rest) ->
  (root : name ** component : Component key value world error **
    (transitionAction step = OInsert root Root component, AttachedRelease name key world error value nameEq owner core component))
firstForcedHeadOwnedRelease (ForcedBundleInsert root component _ _ exact (KeyReleased release) tail) =
  (root ** component ** (exact, release))
firstForcedHeadOwnedRelease (ForcedBundleInsert root component _ _ exact (EarlierForcedRoot absent) tail) = void (absurd absent)
firstForcedHeadOwnedRelease (ForcedBundleRetire root fiber _ _ absent found parent exact tail) = void (absurd absent)
firstForcedHeadOwnedRelease (ForcedBundleRemove root fiber _ _ absent found parent exact tail) = void (absurd absent)
