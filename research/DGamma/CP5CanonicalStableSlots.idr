module DGamma.CP5CanonicalStableSlots

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalPhysicalClasses
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 generationDictionary : {name : Type} -> DecEq name => DecEq (RegistrationGeneration name)
generationDictionary = %search

public export
nameStamp : {name : Type} -> (ne : DecEq name) -> name ->
  List (RegistrationGeneration name) -> Maybe (RegistrationGeneration name)
nameStamp ne nameAt [] = Nothing
nameStamp ne nameAt (stamp :: rest) = case decEq @{ne} nameAt (generationName stamp) of
  Yes _ => Just stamp
  No _ => nameStamp ne nameAt rest

public export
pathOfAddress : BirthAddress -> List Nat
pathOfAddress (RootAnchor anchor) = [0, anchor]
pathOfAddress (GeneratedAnchor above position) = 1 :: position :: pathOfAddress above

public export
optionalAddress : Maybe BirthAddress -> List Nat
optionalAddress Nothing = [0]
optionalAddress (Just address) = let path = pathOfAddress address in S (length path) :: path

public export
rankAtName : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> RegistrationProtocol key value world error -> SystemState name key value world error -> name -> Nat
rankAtName {name} {key} {world} {error} {value} ne protocol end actor =
  maybe 0 (\fiber => maybe 0 id (registrationRank protocol (fiberComponent fiber)))
    (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry end))

public export
0 slotAddressByOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> List (RegistrationGeneration name) -> List (RegistrationEvent name key world error value) ->
  Nat -> name -> Maybe BirthAddress
slotAddressByOwner ne roots births fuel actor = nameStamp ne actor (roots ++ birthStamps births) >>= stableBirthAddress
  (\stamp => rootAnchorIndex (generationDictionary @{ne}) stamp roots)
  (\stamp => retainedLink (generationDictionary @{ne}) stamp births) fuel

public export
0 slotPriorityOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> List (RegistrationEvent name key world error value) -> Nat -> name -> name
slotPriorityOwner ne births 4 actor = actor
slotPriorityOwner ne births _ actor = case nameStamp ne actor (birthStamps births) >>= (\stamp => retainedEventAt (generationDictionary @{ne}) stamp births) of
  Just event => eventParent event
  Nothing => actor

||| The priority tuple begins with the genuine protocol rank, followed by a
||| stable episode owner, role, stable physical owner, and per-class copy.
||| Length prefixes delimit paths; no absolute birth ordinal or incidental
||| registry-list offset is included in the observed key.
public export
0 stableClassPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> RegistrationProtocol key value world error -> SystemState name key value world error ->
  List (RegistrationGeneration name) -> List (RegistrationEvent name key world error value) ->
  Nat -> DecodeClass name -> List Nat
stableClassPrefix ne protocol end roots births fuel (_, Nothing) = [0]
stableClassPrefix ne protocol end roots births fuel (role, Just actor) =
  S (rankAtName ne protocol end (slotPriorityOwner ne births role actor)) ::
    optionalAddress (slotAddressByOwner ne roots births fuel (slotPriorityOwner ne births role actor)) ++
    (role :: optionalAddress (slotAddressByOwner ne roots births fuel actor))

public export
0 seenClassCopies : {name : Type} -> (ne : DecEq name) -> DecodeClass name -> List (DecodeClass name) -> Nat
seenClassCopies ne wanted [] = 0
seenClassCopies ne wanted (here :: later) = case decEq @{classEquality @{ne}} wanted here of
  Yes _ => S (seenClassCopies ne wanted later)
  No _ => seenClassCopies ne wanted later

public export
0 stableKeysByClass : {name : Type} -> (ne : DecEq name) -> (prefixOf : DecodeClass name -> List Nat) ->
  (seen, later : List (DecodeClass name)) -> List (List Nat)
stableKeysByClass ne prefixOf seen [] = []
stableKeysByClass ne prefixOf seen (group :: rest) =
  (prefixOf group ++ [seenClassCopies ne group seen]) :: stableKeysByClass ne prefixOf (group :: seen) rest

public export
0 stableSlotKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> RegistrationProtocol key value world error -> SystemState name key value world error ->
  List (RegistrationGeneration name) -> List (RegistrationEvent name key world error value) ->
  Nat -> List (GuardSlot name key world error value) -> List (List Nat)
stableSlotKeys ne protocol end roots births fuel slots = stableKeysByClass ne
  (stableClassPrefix ne protocol end roots births fuel) [] (map classifySlot slots)

public export
lexKeyLess : List Nat -> List Nat -> Bool
lexKeyLess [] [] = False
lexKeyLess [] (_ :: _) = True
lexKeyLess (_ :: _) [] = False
lexKeyLess (x :: xs) (y :: ys) = case decEq x y of
  Yes _ => lexKeyLess xs ys
  No _ => lt x y

public export
stableKeyOrdinal : List (List Nat) -> List Nat -> Nat
stableKeyOrdinal keys wanted = length (filter (\key => lexKeyLess key wanted) keys)

public export
priorityKeyAt : List (List Nat) -> Nat -> Maybe (List Nat)
priorityKeyAt [] _ = Nothing
priorityKeyAt (head :: _) Z = Just head
priorityKeyAt (_ :: rest) (S i) = priorityKeyAt rest i

||| Ranking counts semantic keys, not storage offsets. The actual checker
||| continues to interpret the physical IDs, so native occurrence/catalogue
||| readback does not need to be rerun against re-sorted aliases.
public export
0 stableSlotPriority : List (List Nat) -> Nat -> Nat
stableSlotPriority keys i = maybe 0 (stableKeyOrdinal keys) (priorityKeyAt keys i)

public export
0 commonInputStableKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  RegistrationProtocol key value world error -> CommonGuardRoster inputs -> List (GuardSlot name key world error value) -> List (List Nat)
commonInputStableKeys ne {endR} {right} protocol roster slots =
  stableSlotKeys ne protocol endR (rootBirthAnchors 0 right) (rightChronology (retainedBirthChronologies (orchestrationSlots roster)))
    (transitionCount right) slots

public export
0 commonInputStablePriority : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  RegistrationProtocol key value world error -> CommonGuardRoster inputs -> List (GuardSlot name key world error value) -> Nat -> Nat
commonInputStablePriority ne protocol roster slots = stableSlotPriority (commonInputStableKeys ne protocol roster slots)
