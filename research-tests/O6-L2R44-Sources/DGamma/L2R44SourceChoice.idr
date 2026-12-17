module DGamma.L2R44SourceChoice

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R42Anchor
import DGamma.L2R42NormalLaws
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R44Priority

%default total
%unbound_implicits off

||| A physical source binding and a key shared with the fixed first
||| root. Only the key is runtime data; the binding is proof evidence.
public export
record SourceOverlap {key, world, error : Type} {value : key -> Type}
  (ne : DecEq Nat) (source : Registry Nat key value world error)
  (root : Component key value world error) (actor : Nat) where
  constructor MkSourceOverlap
  sharedKey : key
  0 sourceFiber : Fiber Nat key value world error
  0 lookupFound : lookupFiber @{ne} actor source = Just sourceFiber
  0 provisionOfActor : Elem sharedKey (dependencies (componentProvisions (fiberComponent sourceFiber)))
  0 provisionOfRoot : Elem sharedKey (dependencies (componentProvisions root))

||| One actual lookup followed by the R42 deterministic intersection.
||| No global key order and no supplied overlap are used by the probe.
public export
sourceOverlapAt : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (actor : Nat) -> Maybe (SourceOverlap ne source root actor)
sourceOverlapAt {key} {world} {error} {value} ne ke source root actor =
  readFiber (lookupFiber @{ne} actor source) Refl
  where
    readFiber : (observed : Maybe (Fiber Nat key value world error)) ->
      (0 found : lookupFiber @{ne} actor source = observed) -> Maybe (SourceOverlap ne source root actor)
    readFiber Nothing found = Nothing
    readFiber (Just cell) found = case findSharedProvision ke
      (dependencies (componentProvisions (fiberComponent cell))) (dependencies (componentProvisions root)) of
        Nothing => Nothing
        Just (Element shared inBoth) => Just (MkSourceOverlap shared cell found (fst inBoth) (snd inBoth))

||| The probe detects any physical source overlap. The returned key
||| need not be the same as the existential witness's key.
export
0 sourceProbeComplete : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (actor : Nat) ->
  (0 witness : SourceOverlap ne source root actor) -> IsJust (sourceOverlapAt ne ke source root actor)
sourceProbeComplete {key} ne ke source root actor (MkSourceOverlap shared cell found held offered) =
  inspectKey (findSharedProvision ke (dependencies (componentProvisions (fiberComponent cell)))
    (dependencies (componentProvisions root))) Refl
    (sharedProvisionWhenPresent ke (dependencies (componentProvisions (fiberComponent cell)))
      (dependencies (componentProvisions root)) shared held offered)
  where
    0 inspectKey : (observed : Maybe (Subset key (\candidate =>
      (Elem candidate (dependencies (componentProvisions (fiberComponent cell))),
       Elem candidate (dependencies (componentProvisions root)))))) ->
      (0 tested : findSharedProvision ke (dependencies (componentProvisions (fiberComponent cell)))
        (dependencies (componentProvisions root)) = observed) ->
      (0 some : IsJust observed) -> IsJust (sourceOverlapAt ne ke source root actor)
    inspectKey Nothing tested some = absurd some
    inspectKey (Just (Element _ _)) tested _ = rewrite found in rewrite tested in ItIsJust

||| A successful search authenticates the selected actor against the
||| original enumeration and its key against the real cut and first root.
public export
ReleaseAnchorChoice : {key, world, error : Type} -> {value : key -> Type} ->
  DecEq Nat -> Registry Nat key value world error -> Component key value world error -> List Nat -> Type
ReleaseAnchorChoice ne source root roster = Subset (DPair Nat (SourceOverlap ne source root)) (\hit => Elem (fst hit) roster)

||| Source-driven choice for one fixed first root. The ranked roster,
||| not the storage order of bindings or the caller's order, is searched.
public export
chooseReleaseAnchor : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (roster : List Nat) -> Maybe (ReleaseAnchorChoice ne source root roster)
chooseReleaseAnchor ne ke source root roster = rankedFirstSupported (sourceOverlapAt ne ke source root) roster

||| Completeness from an actor actually present in the input roster and
||| any of its physical shared provisions, not a supplied decision result.
export
0 sourceChoiceComplete : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (roster : List Nat) -> (actor : Nat) ->
  (0 present : Elem actor roster) -> (0 witness : SourceOverlap ne source root actor) ->
  IsJust (chooseReleaseAnchor ne ke source root roster)
sourceChoiceComplete ne ke source root roster actor present witness =
  rankedSupportComplete (sourceOverlapAt ne ke source root) roster actor present
    (sourceProbeComplete ne ke source root actor witness)

||| Failure rules out every physical overlap among input actors.
export
0 noSourceOverlapOnFailure : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (roster : List Nat) ->
  (0 failure : chooseReleaseAnchor ne ke source root roster = Nothing) ->
  (actor : Nat) -> (0 present : Elem actor roster) -> (0 witness : SourceOverlap ne source root actor) -> Void
noSourceOverlapOnFailure ne ke source root roster failure actor present witness =
  absurd (replace {p = IsJust} failure (sourceChoiceComplete ne ke source root roster actor present witness))

||| Comparison forgets only the source-enumeration-relative member proof.
||| The selected actor and the same deterministic physical probe agree.
export
0 sourceChoicesAgree : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (left, right : List Nat) ->
  (0 uniqueL : DistinctReleaseWord left) -> (0 uniqueR : DistinctReleaseWord right) ->
  (0 intoRight : (actor : Nat) -> (0 present : Elem actor left) -> Elem actor right) ->
  (0 intoLeft : (actor : Nat) -> (0 present : Elem actor right) -> Elem actor left) ->
  the (Maybe (DPair Nat (SourceOverlap ne source root)))
    (map (\(Element hit _) => hit) (chooseReleaseAnchor ne ke source root left)) =
  map (\(Element hit _) => hit) (chooseReleaseAnchor ne ke source root right)
sourceChoicesAgree ne ke source root left right uniqueL uniqueR intoRight intoLeft =
  rankedSupportAgrees (sourceOverlapAt ne ke source root) left right uniqueL uniqueR intoRight intoLeft

||| Read back the exact ordered search without using a membership proof
||| in conversion (useful when the source registry is a closed fixture).
export
0 sourceChoiceScan : {key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq Nat) -> (ke : DecEq key) -> (source : Registry Nat key value world error) ->
  (root : Component key value world error) -> (roster : List Nat) ->
  map (\(Element hit _) => hit) (chooseReleaseAnchor ne ke source root roster) =
  firstSupported (sourceOverlapAt ne ke source root) (rankedActors (rankReleaseWord roster))
sourceChoiceScan ne ke source root roster = rankedSupportValue (sourceOverlapAt ne ke source root) roster
