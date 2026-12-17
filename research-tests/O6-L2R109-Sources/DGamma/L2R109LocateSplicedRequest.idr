module DGamma.L2R109LocateSplicedRequest

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109WholeRelocation
import DGamma.L2R104NativeActionWord
import DGamma.L2R104WordAt
import DGamma.L2R104WordAtAfterFront
import DGamma.L2R104LocateActionWord
import DGamma.L2R109RequestLength

%default total
%unbound_implicits off

||| Recover a real edge of the stored whole tape from its request at
||| an offset after the physical prefix. This does not fire the edge.
export
0 locateSplicedRequest : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, mid, z : SystemState name key value world error} -> (run : Transitions a z) ->
  (front : Transitions a mid) -> (rest : List (Action name key value world error, RuleTag)) ->
  {0 k : Nat} -> (0 count : transitionCount front = k) -> (offset : Nat) ->
  (op : Action name key value world error) -> (tag : RuleTag) ->
  (0 split : nativeRequests run = nativeRequests front ++ rest) ->
  (0 read : wordAt offset rest = Just (op, tag)) ->
  (site : LocatedActionOccurrence op run ** locatedActionOrdinal site = k + offset)
locateSplicedRequest {name} {key} {world} {error} {value} run front rest {k} count offset op tag split read =
  locateActionWord run op (k + offset)
    (trans (mapAt (k + offset) (nativeRequests run)) (cong (map fst)
      (trans (cong2 wordAt (cong (+ offset) (sym (trans (requestLength front) count))) split)
        (trans (wordAtAfterFront (nativeRequests front) rest offset) read))))
  where
    0 mapAt : (slot : Nat) -> (word : List (Action name key value world error, RuleTag)) ->
      wordAt slot (map fst word) = map fst (wordAt slot word)
    mapAt _ [] = Refl
    mapAt Z (_ :: _) = Refl
    mapAt (S slot) (_ :: tail) = mapAt slot tail
