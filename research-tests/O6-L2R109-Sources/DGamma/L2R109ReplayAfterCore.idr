module DGamma.L2R109ReplayAfterCore

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109ReplayOriginalGrammar
import DGamma.L2R109AvailabilityEndValid

%default total
%unbound_implicits off

||| Replay the recognized original suffix exactly at the state returned
||| by R108. The only cross-boundary equality is of ordered snapshots.
export
replayAfterCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, oldLast, late, final : SystemState name key value world error} ->
  {0 oldCore : Transitions a oldLast} -> {0 k : Nat} ->
  {0 owner, child, root : name} -> {0 moving : Component key value world error} ->
  {0 lateEdge : Transition oldLast late} -> {0 cut : PhysicalCut oldCore k} ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value oldCore} ->
  {0 suffix : Transitions late final} -> OriginalSuffixGrammar suffix ->
  (core : ReachedCore owner child root moving lateEdge cut prior) ->
  ReplayedSuffix suffix (reachedState core)
replayAfterCore grammar core = replayOriginalGrammar grammar (reachedState core) (sym (endpointSnapshot core))
  (availabilityEndValid (reachedTrail core) (reachedRequests core))
