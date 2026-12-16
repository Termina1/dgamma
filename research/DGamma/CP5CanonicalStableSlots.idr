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

private
0 generationDictionary : {name : Type} -> DecEq name => DecEq (RegistrationGeneration name)
generationDictionary = %search

private
nameStamp : {name : Type} -> (ne : DecEq name) -> name ->
  List (RegistrationGeneration name) -> Maybe (RegistrationGeneration name)
nameStamp ne nameAt [] = Nothing
nameStamp ne nameAt (stamp :: rest) = case decEq @{ne} nameAt (generationName stamp) of
  Yes _ => Just stamp
  No _ => nameStamp ne nameAt rest

private
pathOfAddress : BirthAddress -> List Nat
pathOfAddress (RootAnchor anchor) = [anchor]
pathOfAddress (GeneratedAnchor above position) = pathOfAddress above ++ [position]

private
optionalAddress : Maybe BirthAddress -> List Nat
optionalAddress Nothing = [0]
optionalAddress (Just address) = let path = pathOfAddress address in S (length path) :: path

private
rankAtName : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> RegistrationProtocol key value world error -> SystemState name key value world error -> name -> Nat
rankAtName {name} {key} {world} {error} {value} ne protocol end actor =
  maybe 0 (\fiber => maybe 0 id (registrationRank protocol (fiberComponent fiber)))
    (lookupFiber {name} {key} {value} {world} {error} @{ne} actor (registry end))

||| The priority tuple begins with the genuine protocol rank, followed by a
||| stable episode owner, role, stable physical owner, and per-class copy.
||| Length prefixes delimit paths; no absolute birth ordinal or incidental
||| registry-list offset is included in the observed key.
public export
0 stableSlotKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> RegistrationProtocol key value world error -> SystemState name key value world error ->
  List (RegistrationGeneration name) -> List (RegistrationEvent name key world error value) ->
  Nat -> List (GuardSlot name key world error value) -> List (List Nat)
stableSlotKeys {name} {key} {world} {error} {value} ne protocol end roots births fuel slots = walk [] slots
  where
    0 addressOf : name -> Maybe BirthAddress
    addressOf actor = nameStamp ne actor (roots ++ birthStamps births) >>= stableBirthAddress
      (\stamp => rootAnchorIndex (generationDictionary @{ne}) stamp roots)
      (\stamp => retainedLink (generationDictionary @{ne}) stamp births) fuel

    0 controlOwner : name -> name
    controlOwner actor = case nameStamp ne actor (birthStamps births) >>= (\stamp => retainedEventAt (generationDictionary @{ne}) stamp births) of
      Just event => eventParent event
      Nothing => actor

    0 group : (owner : name) -> (class, position : Nat) -> Maybe BirthAddress -> List Nat
    group owner class position child = S (rankAtName ne protocol end owner) ::
      optionalAddress (addressOf owner) ++ (class :: optionalAddress child ++ [position])

    0 keyFor : GuardSlot name key world error value -> Nat -> List Nat
    keyFor (MkGuardSlot RootInputSlot _ _) position = [0, position]
    keyFor (MkGuardSlot (RegistrationSlot parent _) _ action) position = group parent 1 position (addressOf (actionOwner action))
    keyFor (MkGuardSlot GeneratedControlSlot _ (ORetire actor)) position = group (controlOwner actor) 2 position (addressOf actor)
    keyFor (MkGuardSlot GeneratedControlSlot _ (ORemove actor)) position = group (controlOwner actor) 3 position (addressOf actor)
    keyFor (MkGuardSlot GeneratedControlSlot _ other) position = group (actionOwner other) 4 position Nothing
    keyFor (MkGuardSlot (ActivationSlot _) _ action) position = group (actionOwner action) 5 position Nothing

    0 seenCopies : DecodeClass name -> List (DecodeClass name) -> Nat
    seenCopies wanted [] = 0
    seenCopies wanted (here :: later) = case decEq @{classEquality @{ne}} wanted here of
      Yes _ => S (seenCopies wanted later)
      No _ => seenCopies wanted later

    0 walk : List (DecodeClass name) -> List (GuardSlot name key world error value) -> List (List Nat)
    walk seen [] = []
    walk seen (head :: rest) = keyFor head (seenCopies (classifySlot head) seen) :: walk (classifySlot head :: seen) rest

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

export
0 commonInputStablePriority : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  RegistrationProtocol key value world error -> CommonGuardRoster inputs -> List (GuardSlot name key world error value) -> Nat -> Nat
commonInputStablePriority ne {endR} {right} protocol roster slots = stableSlotPriority
  (stableSlotKeys ne protocol endR (rootBirthAnchors 0 right) (rightChronology (retainedBirthChronologies (orchestrationSlots roster)))
    (transitionCount right) slots)
