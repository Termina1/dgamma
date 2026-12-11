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
