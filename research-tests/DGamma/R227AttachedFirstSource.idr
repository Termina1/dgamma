module DGamma.R227AttachedFirstSource

import DGamma.Core
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4DeletionSelectedForeignOrchestration
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The first forced birth cannot cite an earlier root in an empty bundle.
export
0 firstReasonReleased :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {actor : name} ->
  {first, finish : SystemState name key value world error} -> {core : Transitions first finish} ->
  {component : Component key value world error} ->
  AttachedReason nameEq actor core [] component ->
  AttachedRelease name key world error value nameEq actor core component
firstReasonReleased (KeyReleased actualRelease) = actualRelease
firstReasonReleased (EarlierForcedRoot prior) = void (uninhabited prior)
