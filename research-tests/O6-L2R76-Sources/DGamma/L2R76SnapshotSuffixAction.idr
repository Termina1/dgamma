module DGamma.L2R76SnapshotSuffixAction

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

%default total
%unbound_implicits off

||| The only two suffix effects inherited from R72. This grammar says
||| nothing about edge success, endpoints, or whether a Retire is external.
public export
data SnapshotSuffixAction : {name, key, world, error : Type} -> {value : key -> Type} -> Action name key value world error -> Type where
  SnapshotRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> {comp : Component key value world error} -> SnapshotSuffixAction (OInsert actor Root comp)
  SnapshotRetire : {name, key, world, error : Type} -> {value : key -> Type} ->
    {actor : name} -> SnapshotSuffixAction (ORetire {key} {value} {world} {error} actor)
