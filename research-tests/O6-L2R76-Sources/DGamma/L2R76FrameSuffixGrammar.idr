module DGamma.L2R76FrameSuffixGrammar

import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R75NativeRequests
import DGamma.L2R76SnapshotSuffixAction

%default total
%unbound_implicits off

||| Discard the intermediate restored endpoints, keeping the grammar of
||| the exact old continuation. The later fold uses the actual mixed tape.
export
0 frameSuffixGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} ->
  {a, b, c, d : SystemState name key value world error} -> {old : Transitions a b} -> {new : Transitions c d} ->
  NativeSuffixFrames ne ke old new -> All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests old)
frameSuffixGrammar SuffixFramesEnd = []
frameSuffixGrammar (SuffixFramesRoot _ _ _ _ _ _ rest) = SnapshotRoot :: frameSuffixGrammar rest
frameSuffixGrammar (SuffixFramesRetire _ _ _ _ _ rest) = SnapshotRetire :: frameSuffixGrammar rest
