module DGamma.CP5NativeCandidateIDs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5L3R7LocateObservedAction
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
idAtSite : List Nat -> Nat -> Maybe Nat
idAtSite [] _ = Nothing
idAtSite (head :: _) Z = Just head
idAtSite (_ :: tail) (S site) = idAtSite tail site

private
0 readIDFromWord :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) ->
  CanonicalWord ne ke (map label ids) tape -> (site : Nat) ->
  rawClosingActionAt name key world error value site tape = map label (idAtSite ids site)
readIDFromWord label [] WordEnd site = Refl
readIDFromWord label (head :: rest) (WordStep (label head) tag checked tail aligned) Z = Refl
readIDFromWord label (head :: rest) (WordStep (label head) tag checked tail aligned) (S site) = readIDFromWord label rest aligned site
private
0 readIDMember : (ids : List Nat) -> (site : Nat) -> {id : Nat} -> idAtSite ids site = Just id -> Elem id ids
readIDMember [] site Refl impossible
readIDMember (id :: _) Z Refl = Here
readIDMember (_ :: tail) (S site) found = There (readIDMember tail site found)

private
0 selectIDSite : (ids : List Nat) -> {id : Nat} -> Elem id ids -> (site : Nat ** idAtSite ids site = Just id)
selectIDSite (_ :: _) Here = (Z ** Refl)
selectIDSite (_ :: tail) (There member) = case selectIDSite tail member of
  (site ** found) => (S site ** found)

private
0 sameIDSite : (ids : List Nat) -> UniqueKeys ids -> (x, y : Nat) -> {id : Nat} ->
  idAtSite ids x = Just id -> idAtSite ids y = Just id -> x = y
sameIDSite [] UniqueNil x y Refl _ impossible
sameIDSite (_ :: _) (UniqueCons _ _) Z Z _ _ = Refl
sameIDSite (id :: rest) (UniqueCons fresh _) Z (S y) Refl found = void (fresh (readIDMember rest y found))
sameIDSite (id :: rest) (UniqueCons fresh _) (S x) Z found Refl = void (fresh (readIDMember rest x found))
sameIDSite (_ :: rest) (UniqueCons _ unique) (S x) (S y) first second = cong S (sameIDSite rest unique x y first second)

||| A physical occurrence in a checked word determines its own numbered
||| slot. Label equality is read from the exact position, not from search
||| by function-valued component equality.
export
0 nativeIDOfOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> CanonicalWord ne ke (map label ids) tape ->
  {action : Action name key value world error} -> (at : LocatedActionOccurrence action tape) ->
  (id : Nat ** (idAtSite ids (locatedActionOrdinal at) = Just id, Elem id ids, label id = action))
nativeIDOfOccurrence {name} {key} {world} {error} {value} {tape} label ids word {action} at =
  atReadback (idAtSite ids (locatedActionOrdinal at)) Refl
  where
    0 atReadback : (seen : Maybe Nat) -> idAtSite ids (locatedActionOrdinal at) = seen ->
      (id : Nat ** (idAtSite ids (locatedActionOrdinal at) = Just id, Elem id ids, label id = action))
    atReadback Nothing exact = void (nothingIsNotJust (trans (sym (trans (readIDFromWord label ids word (locatedActionOrdinal at)) (cong (map label) exact)))
      (rawClosingActionAtLocated name key world error value tape action at)))
    atReadback (Just id) exact = (id ** (exact, readIDMember ids (locatedActionOrdinal at) exact,
      justInjective (trans (sym (trans (readIDFromWord label ids word (locatedActionOrdinal at)) (cong (map label) exact)))
        (rawClosingActionAtLocated name key world error value tape action at))))

||| Read back a nominated common slot at its actual physical position.
export
0 nativeOccurrenceAtID :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {start, end : SystemState name key value world error} -> {tape : Transitions start end} ->
  (label : Nat -> Action name key value world error) -> (ids : List Nat) -> CanonicalWord ne ke (map label ids) tape ->
  {id : Nat} -> Elem id ids -> {action : Action name key value world error} -> label id = action ->
  (at : LocatedActionOccurrence action tape ** idAtSite ids (locatedActionOrdinal at) = Just id)
nativeOccurrenceAtID {name} {key} {world} {error} {value} {tape} label ids word {id} member {action} exact =
  case selectIDSite ids member of
    (site ** found) => case l3r7LocateObservedAction tape site action
      (trans (readIDFromWord label ids word site) (trans (cong (map label) found) (cong Just exact))) of
        (at ** ordinal) => (at ** trans (cong (idAtSite ids) ordinal) found)

||| Pair two physical executions of the same distinct slot IDs. Orders may
||| differ; the shared labels are literal in the chosen reference namespace.
public export
record NativeCandidateIDs {name, key, world, error : Type} {value : key -> Type}
  (ne : DecEq name) (ke : DecEq key) {initial, endL, endR : SystemState name key value world error}
  (left : Transitions initial endL) (right : Transitions initial endR) where
  constructor MkNativeCandidateIDs
  0 sharedLabel : Nat -> Action name key value world error
  0 ownedIDsL : List Nat
  0 ownedIDsR : List Nat
  0 distinctIDsL : UniqueKeys ownedIDsL
  0 distinctIDsR : UniqueKeys ownedIDsR
  0 physicalWordL : CanonicalWord ne ke (map sharedLabel ownedIDsL) left
  0 physicalWordR : CanonicalWord ne ke (map sharedLabel ownedIDsR) right
  0 leftIDsInRight : (id : Nat) -> Elem id ownedIDsL -> Elem id ownedIDsR
  0 rightIDsInLeft : (id : Nat) -> Elem id ownedIDsR -> Elem id ownedIDsL

export
0 candidateIDPeer :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (matched : NativeCandidateIDs ne ke left right) -> {action : Action name key value world error} ->
  (source : LocatedActionOccurrence action left) ->
  (target : LocatedActionOccurrence action right ** id : Nat **
    (idAtSite (ownedIDsL matched) (locatedActionOrdinal source) = Just id,
     idAtSite (ownedIDsR matched) (locatedActionOrdinal target) = Just id))
candidateIDPeer matched source = case nativeIDOfOccurrence (sharedLabel matched) (ownedIDsL matched) (physicalWordL matched) source of
  (id ** (atSource, member, exact)) => case nativeOccurrenceAtID (sharedLabel matched) (ownedIDsR matched) (physicalWordR matched)
      (leftIDsInRight matched id member) exact of
    (target ** atTarget) => (target ** id ** (atSource, atTarget))

public export
0 reverseCandidateIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  NativeCandidateIDs ne ke left right -> NativeCandidateIDs ne ke right left
reverseCandidateIDs (MkNativeCandidateIDs label ls rs uniqueL uniqueR physicalL physicalR leftToRight rightToLeft) =
  MkNativeCandidateIDs label rs ls uniqueR uniqueL physicalR physicalL rightToLeft leftToRight

export
0 candidateIDPeerBack :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (matched : NativeCandidateIDs ne ke left right) -> {action : Action name key value world error} ->
  (target : LocatedActionOccurrence action right) ->
  (source : LocatedActionOccurrence action left ** id : Nat **
    (idAtSite (ownedIDsR matched) (locatedActionOrdinal target) = Just id,
     idAtSite (ownedIDsL matched) (locatedActionOrdinal source) = Just id))
candidateIDPeerBack matched target = case nativeIDOfOccurrence (sharedLabel matched) (ownedIDsR matched) (physicalWordR matched) target of
  (id ** (atTarget, member, exact)) => case nativeOccurrenceAtID (sharedLabel matched) (ownedIDsL matched) (physicalWordL matched)
      (rightIDsInLeft matched id member) exact of
    (source ** atSource) => (source ** id ** (atTarget, atSource))

||| Native raw freshness transports across literal shared IDs. Equality of
||| an original raw birth's sites fixes the original slot ID, and the same
||| ID has only one actual selected site, even when other labels repeat.
export
0 candidateUniqueFromIDs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  NativeCandidateIDs ne ke left right -> UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right
candidateUniqueFromIDs {name} {key} {world} {error} {value} matched unique = MkUniqueRawNameInsertions sameBirth
  where
    0 sameBirth : (actor : name) -> (p, q : Parent name) -> (c, d : Component key value world error) ->
      (a : LocatedActionOccurrence (OInsert actor p c) right) -> (b : LocatedActionOccurrence (OInsert actor q d) right) ->
      locatedActionOrdinal a = locatedActionOrdinal b
    sameBirth actor p q c d a b = case candidateIDPeerBack matched a of
      (originA ** idA ** (aID, originAID)) => case candidateIDPeerBack matched b of
        (originB ** idB ** (bID, originBID)) => sameIDSite (ownedIDsR matched) (distinctIDsR matched)
          (locatedActionOrdinal a) (locatedActionOrdinal b) aID
          (trans bID (cong Just (sym (justInjective (trans (sym originAID)
            (trans (cong (idAtSite (ownedIDsL matched)) (uniqueInsertionPosition unique actor p q c d originA originB)) originBID))))))
