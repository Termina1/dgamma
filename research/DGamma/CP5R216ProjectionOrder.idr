module DGamma.CP5R216ProjectionOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableMappedOrderSpike
import DGamma.CP5O20SupportedReferenceSpike
import DGamma.CP5R216RightReleaseRanges
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 noBeforeUniqueHead : {a : Type} -> {x, y : a} -> {tail : List a} -> Not (Elem y tail) -> BeforeIn x y (y :: tail) -> Void
noBeforeUniqueHead absent (BeforeHere later) = absent later
noBeforeUniqueHead absent (BeforeThere earlier) = absent (laterMember earlier)
  where
    0 laterMember : {xs : List a} -> BeforeIn x y xs -> Elem y xs
    laterMember (BeforeHere after) = There after
    laterMember (BeforeThere later) = There (laterMember later)

||| Only forward pair order on the selected subroster is necessary. A
||| first differing head would have to precede the target's unique head.
export
0 sameRosterFromForwardOrder : {a : Type} -> (idEq : DecEq a) -> (source, target : List a) ->
  UniqueActors source -> UniqueActors target ->
  ((item : a) -> Elem item source -> Elem item target) -> ((item : a) -> Elem item target -> Elem item source) ->
  ((x, y : a) -> BeforeIn x y source -> BeforeIn x y target) -> source = target
sameRosterFromForwardOrder idEq [] [] _ _ to from ordered = Refl
sameRosterFromForwardOrder idEq [] (y :: ys) _ _ to from ordered = void (absurd (from y Here))
sameRosterFromForwardOrder idEq (x :: xs) [] _ _ to from ordered = void (absurd (to x Here))
sameRosterFromForwardOrder idEq (x :: xs) (y :: ys) (DistinctActor xAway xsUnique) (DistinctActor yAway ysUnique) to from ordered =
  case decEq @{idEq} x y of
    Yes Refl => cong (x ::) (sameRosterFromForwardOrder idEq xs ys xsUnique ysUnique
      (\item, member => case to item (There member) of Here => void (xAway member); There found => found)
      (\item, member => case from item (There member) of Here => void (yAway member); There found => found)
      (\earlier, later, before => case ordered earlier later (BeforeThere before) of
        BeforeHere present => void (xAway (firstIn before))
        BeforeThere inside => inside))
    No different => case from y Here of
      Here => void (different Refl)
      There later => void (noBeforeUniqueHead yAway (ordered x y (BeforeHere later)))
  where
    0 firstIn : {before, after : a} -> {items : List a} -> BeforeIn before after items -> Elem before items
    firstIn (BeforeHere _) = Here
    firstIn (BeforeThere later) = There (firstIn later)

0 bearingMembers : {a : Type} -> {x : a} -> (mark : a -> Bool) -> (xs : List a) ->
  (Elem x (bearingOrder mark xs) -> (Elem x xs, mark x = True),
   mark x = True -> Elem x xs -> Elem x (bearingOrder mark xs))
bearingMembers mark [] = (\inhere => absurd inhere, \marked, inhere => absurd inhere)
bearingMembers {x} mark (y :: ys) = case markCases (mark y) of
  Left free => (\inhere => case fst (bearingMembers mark ys) (replace {p = Elem x} (bearingConsFree mark y ys free) inhere) of
                   (later, marked) => (There later, marked),
                \marked, inhere => case inhere of
                  Here => void (case trans (sym free) marked of Refl impossible)
                  There rest => replace {p = Elem x} (sym (bearingConsFree mark y ys free)) (snd (bearingMembers mark ys) marked rest))
  Right root => (\inhere => case replace {p = Elem x} (bearingConsMarked mark y ys root) inhere of
                   Here => (Here, root)
                   There later => case fst (bearingMembers mark ys) later of (rest, marked) => (There rest, marked),
                 \marked, inhere => replace {p = Elem x} (sym (bearingConsMarked mark y ys root))
                   (case inhere of Here => Here; There rest => There (snd (bearingMembers mark ys) marked rest)))

0 beforeBearingImpliesBefore :
  {a : Type} -> {x, y : a} -> (mark : a -> Bool) -> (xs : List a) ->
  BeforeIn x y (bearingOrder mark xs) -> (BeforeIn x y xs, mark x = True, mark y = True)
beforeBearingImpliesBefore mark [] before impossible
beforeBearingImpliesBefore {x} {y} mark (z :: zs) before = case markCases (mark z) of
  Left free => case beforeBearingImpliesBefore mark zs (replace {p = BeforeIn x y} (bearingConsFree mark z zs free) before) of
    (inside, rootX, rootY) => (BeforeThere inside, rootX, rootY)
  Right root => case replace {p = BeforeIn x y} (bearingConsMarked mark z zs root) before of
    BeforeHere later => case fst (bearingMembers mark zs) later of
      (member, rootY) => (BeforeHere member, root, rootY)
    BeforeThere later => case beforeBearingImpliesBefore mark zs later of
      (inside, rootX, rootY) => (BeforeThere inside, rootX, rootY)

0 beforeIncludesBearing :
  {a : Type} -> {x, y : a} -> (mark : a -> Bool) -> (xs : List a) ->
  BeforeIn x y xs -> mark x = True -> mark y = True -> BeforeIn x y (bearingOrder mark xs)
beforeIncludesBearing {x} {y} mark (_ :: rest) (BeforeHere later) xMarked yMarked =
  replace {p = BeforeIn x y} (sym (bearingConsMarked mark x rest xMarked))
    (BeforeHere (snd (bearingMembers mark rest) yMarked later))
beforeIncludesBearing {x} {y} mark (head :: rest) (BeforeThere inside) xMarked yMarked =
  case markCases (mark head) of
    Left free => replace {p = BeforeIn x y} (sym (bearingConsFree mark head rest free))
      (beforeIncludesBearing mark rest inside xMarked yMarked)
    Right root => replace {p = BeforeIn x y} (sym (bearingConsMarked mark head rest root))
      (BeforeThere (beforeIncludesBearing mark rest inside xMarked yMarked))

0 bearingRosterUnique : {a : Type} -> (mark : a -> Bool) -> (xs : List a) -> UniqueActors xs -> UniqueActors (bearingOrder mark xs)
bearingRosterUnique mark [] EmptyActors = EmptyActors
bearingRosterUnique mark (head :: tail) (DistinctActor absent unique) = case markCases (mark head) of
  Left free => replace {p = UniqueActors} (sym (bearingConsFree mark head tail free)) (bearingRosterUnique mark tail unique)
  Right root => replace {p = UniqueActors} (sym (bearingConsMarked mark head tail root))
    (DistinctActor (\later => absent (bearingMemberSource mark tail later)) (bearingRosterUnique mark tail unique))

||| Weak alignment conclusion: only the LEFT-selected owner order survives
||| on the inverse-renamed right list. No equality of block tapes or cuts.
export
0 bearingProjectionFromOwnerOrder :
  {a : Type} -> (idEq : DecEq a) -> (mark : a -> Bool) -> (source, target : List a) ->
  UniqueActors source -> UniqueActors target ->
  ((item : a) -> Elem item source -> Elem item target) -> ((item : a) -> Elem item target -> Elem item source) ->
  ((x, y : a) -> mark x = True -> mark y = True -> BeforeIn x y source -> BeforeIn x y target) ->
  bearingOrder mark source = bearingOrder mark target
bearingProjectionFromOwnerOrder idEq mark source target uniqueSource uniqueTarget to from ordered =
  sameRosterFromForwardOrder idEq (bearingOrder mark source) (bearingOrder mark target)
    (bearingRosterUnique mark source uniqueSource) (bearingRosterUnique mark target uniqueTarget)
    (\item, member => case fst (bearingMembers mark source) member of
      (inSource, marked) => snd (bearingMembers mark target) marked (to item inSource))
    (\item, member => case fst (bearingMembers mark target) member of
      (inTarget, marked) => snd (bearingMembers mark source) marked (from item inTarget))
    (\x, y, before => case beforeBearingImpliesBefore mark source before of
      (inSource, markX, markY) => beforeIncludesBearing mark target (ordered x y markX markY inSource) markX markY)

0 actorsFromUniqueKeys : {a : Type} -> {xs : List a} -> UniqueKeys xs -> UniqueActors xs
actorsFromUniqueKeys UniqueNil = EmptyActors
actorsFromUniqueKeys (UniqueCons fresh tail) = DistinctActor fresh (actorsFromUniqueKeys tail)

0 actorUniqueUnderRenaming : {a : Type} -> (renaming : NameBijection a) -> (xs : List a) ->
  UniqueActors xs -> UniqueActors (map (renameBackward renaming) xs)
actorUniqueUnderRenaming renaming [] EmptyActors = EmptyActors
actorUniqueUnderRenaming renaming (head :: rest) (DistinctActor absent unique) =
  DistinctActor (\member => case mapLookup rest member of
    (original ** (whereIn, same)) => absent (replace {p = \n => Elem n rest}
      (trans (sym (renameRightInverse renaming original)) (trans (cong (renameForward renaming) same) (renameRightInverse renaming head))) whereIn))
    (actorUniqueUnderRenaming renaming rest unique)
  where
    0 mapLookup : {wanted : a} -> (items : List a) -> Elem wanted (map (renameBackward renaming) items) ->
      (before : a ** (Elem before items, renameBackward renaming before = wanted))
    mapLookup [] seen = absurd seen
    mapLookup (item :: items) Here = (item ** (Here, Refl))
    mapLookup (item :: items) (There later) = case mapLookup items later of
      (original ** (whereIn, same)) => (original ** (There whereIn, same))

||| Connect the restricted physical owner-order producer to the exact R215
||| goal. The pairwise callback need only cover the LEFT native marks; its
||| sufficient origin/range construction is not an external theorem premise.
export
0 leftBearingTargetFromRightOwnerOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, lo, ro : SystemState name key value world error} ->
  {left : Transitions first lo} -> {right : Transitions first ro} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule lhs) (canonicalSchedule rhs) ->
  ((a, b : name) ->
    nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)) a = True ->
    nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)) b = True ->
    BeforeIn a b (supportOrder (canonicalSchedule lhs)) ->
    BeforeIn (renameForward (currentNameBijection (endpointRenaming inputs)) a)
             (renameForward (currentNameBijection (endpointRenaming inputs)) b) (supportOrder (canonicalSchedule rhs))) ->
  LeftBearingTargetOrder inputs lhs rhs
leftBearingTargetFromRightOwnerOrder {name} {nameEq} inputs lhs rhs matching paired =
  case stableMappedCarriers (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule lhs) (canonicalSchedule rhs) matching of
    (to, from) => bearingProjectionFromOwnerOrder nameEq
      (nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)))
      (supportOrder (canonicalSchedule lhs))
      (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rhs)))
      (actorsFromUniqueKeys (orderUnique (supportLinearization (canonicalSchedule lhs))))
      (actorUniqueUnderRenaming (currentNameBijection (endpointRenaming inputs)) (supportOrder (canonicalSchedule rhs))
        (actorsFromUniqueKeys (orderUnique (supportLinearization (canonicalSchedule rhs))))) to from
      (\a, b, rootA, rootB, before => inverseDirection (currentNameBijection (endpointRenaming inputs)) a b (paired a b rootA rootB before))
  where
    0 inverseDirection : (phi : NameBijection name) -> (a, b : name) ->
      BeforeIn (renameForward phi a) (renameForward phi b) (supportOrder (canonicalSchedule rhs)) ->
      BeforeIn a b (map (renameBackward phi) (supportOrder (canonicalSchedule rhs)))
    inverseDirection phi a b before =
      replace {p = \n => BeforeIn n b (map (renameBackward phi) (supportOrder (canonicalSchedule rhs)))} (renameLeftInverse phi a)
        (replace {p = \n => BeforeIn (renameBackward phi (renameForward phi a)) n (map (renameBackward phi) (supportOrder (canonicalSchedule rhs)))}
          (renameLeftInverse phi b) (o20BeforeMap (renameBackward phi) before))

||| Same real left support order supplies both distinct member identities.
0 uniqueBeforeMembers : {a : Type} -> {x, y : a} -> {xs : List a} ->
  UniqueActors xs -> BeforeIn x y xs -> (Elem x xs, Elem y xs, Not (x = y))
uniqueBeforeMembers (DistinctActor fresh later) (BeforeHere occurs) =
  (Here, There occurs, \same => case same of Refl => fresh occurs)
uniqueBeforeMembers (DistinctActor fresh later) (BeforeThere ordered) =
  case uniqueBeforeMembers later ordered of
    (firstMember, secondMember, distinct) => (There firstMember, There secondMember, distinct)

0 mappedOwnersFromCorePair :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} -> {a, b : name} ->
  {first, lo : SystemState name key value world error} -> (rightTrace : Transitions first lo) -> {roster : List name} ->
  (rightBlocks : ActorBlockDecomposition name key world error value nameEq keyEq roster rightTrace) ->
  (phi : NameBijection name) ->
  (memberA : Elem (renameForward phi a) roster) -> (memberB : Elem (renameForward phi b) roster) -> Not (a = b) ->
  (childA : name ** childB : name **
    coreA : OwnedCoreRelease name key world error value nameEq keyEq (renameForward phi a) childA (decomposedBlock rightBlocks (renameForward phi a) memberA) **
    coreB : OwnedCoreRelease name key world error value nameEq keyEq (renameForward phi b) childB (decomposedBlock rightBlocks (renameForward phi b) memberB) **
    LT (locatedActionOrdinal (ownedReleaseOccurrence coreA)) (locatedActionOrdinal (ownedReleaseOccurrence coreB))) ->
  BeforeIn (renameForward phi a) (renameForward phi b) roster
mappedOwnersFromCorePair {a} {b} rightTrace blocks phi memberA memberB distinct (_ ** _ ** coreA ** coreB ** order) =
  orderedReleasesDetermineOwnerOrder rightTrace blocks memberA memberB
    (\same => distinct (trans (sym (renameLeftInverse phi a)) (trans (cong (renameBackward phi) same) (renameLeftInverse phi b))))
    _ _ (ownedReleaseBegin coreA, ownedReleaseEnd coreA) (ownedReleaseBegin coreB, ownedReleaseEnd coreB) order

||| The physical sufficient seam, with no supplied right BeforeIn, right
||| mark or same segmentation. The core images must really be produced at
||| the replay/deletion boundary; this function is not itself that producer.
export
0 leftBearingTargetFromRightCoreImages :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, lo, ro : SystemState name key value world error} ->
  {left : Transitions first lo} -> {right : Transitions first ro} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  (matching : MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule lhs) (canonicalSchedule rhs)) ->
  ((a, b : name) ->
    nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)) a = True ->
    nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)) b = True ->
    (aIn : Elem a (supportOrder (canonicalSchedule lhs))) -> (bIn : Elem b (supportOrder (canonicalSchedule lhs))) ->
    BeforeIn a b (supportOrder (canonicalSchedule lhs)) ->
    (childA : name ** childB : name **
     coreA : OwnedCoreRelease name key world error value nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) a) childA
       (decomposedBlock (canonicalActorBlockDecomposition rhs) _ (leftSupportMapped matching a aIn)) **
     coreB : OwnedCoreRelease name key world error value nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) b) childB
       (decomposedBlock (canonicalActorBlockDecomposition rhs) _ (leftSupportMapped matching b bIn)) **
     LT (locatedActionOrdinal (ownedReleaseOccurrence coreA)) (locatedActionOrdinal (ownedReleaseOccurrence coreB)))) ->
  LeftBearingTargetOrder inputs lhs rhs
leftBearingTargetFromRightCoreImages inputs lhs rhs matching produce =
  leftBearingTargetFromRightOwnerOrder inputs lhs rhs matching
    (\a, b, markA, markB, earlier => case uniqueBeforeMembers (actorsFromUniqueKeys (orderUnique (supportLinearization (canonicalSchedule lhs)))) earlier of
      (aIn, bIn, different) => mappedOwnersFromCorePair (canonicalTrace (canonicalSchedule rhs)) (canonicalActorBlockDecomposition rhs)
        (currentNameBijection (endpointRenaming inputs)) (leftSupportMapped matching a aIn) (leftSupportMapped matching b bIn)
        different (produce a b markA markB aIn bIn earlier))

||| Consume exactly the weak target order. This returns the stable selection
||| path, not Eq62 applicability or a native WholeBlockSwapDerivation.
export
0 alignStableCanonicalUnderReleaseOrder :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, lo, ro : SystemState name key value world error} ->
  {left : Transitions first lo} -> {right : Transitions first ro} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  MappedCanonicalSupportOrders name key world error value protocol nameEq keyEq left right
    (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule lhs) (canonicalSchedule rhs) ->
  LeftBearingTargetOrder inputs lhs rhs ->
  StablePath (nativeBlockMarked (supportOrder (canonicalSchedule lhs)) (decomposedBlock (canonicalActorBlockDecomposition lhs)))
    (supportOrder (canonicalSchedule lhs)) (map (renameBackward (currentNameBijection (endpointRenaming inputs))) (supportOrder (canonicalSchedule rhs)))
alignStableCanonicalUnderReleaseOrder {nameEq} inputs lhs rhs matching projected =
  case stableMappedCarriers (currentNameBijection (endpointRenaming inputs)) (canonicalSchedule lhs) (canonicalSchedule rhs) matching of
    (to, from) => alignStable nameEq _ (supportOrder (canonicalSchedule lhs)) _
      (actorsFromUniqueKeys (orderUnique (supportLinearization (canonicalSchedule lhs))))
      (actorUniqueUnderRenaming (currentNameBijection (endpointRenaming inputs)) (supportOrder (canonicalSchedule rhs))
        (actorsFromUniqueKeys (orderUnique (supportLinearization (canonicalSchedule rhs))))) to from projected
