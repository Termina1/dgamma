module DGamma.R273PendingFirstRelease

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R247FirstForcedRelease
import DGamma.R262NativeWord
import DGamma.R268NativeCut
import DGamma.R268ReadWord

%default total
%unbound_implicits off

||| At empty history the pending birth has to have its own native shared
||| release in the enlarged core, not a reason from a later image cell.
public export
0 r273PendingFirstRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner, root : name} -> {component : Component key value world error} ->
  {opened, boundary, last : SystemState name key value world error} -> {core : Transitions opened boundary} ->
  {exterior : Transitions boundary last} -> {word : List (Action name key value world error, RuleTag)} ->
  (read : R268ReadWord exterior ((OInsert root Root component, OInsertTag) :: word)) ->
  OrderedForcedRootBundle nameEq owner core [] (cutFront (readSplit read)) ->
  AttachedRelease name key world error value nameEq owner core component
r273PendingFirstRelease (MkR268ReadWord (MkR268NativeCut _ _ _ _ _) (R262NativeStep _ _ label _ _)) ordered =
  r247FirstForcedRelease ordered label
