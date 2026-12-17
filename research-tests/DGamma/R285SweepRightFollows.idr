module DGamma.R285SweepRightFollows

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R285PendingLeft
import DGamma.R285Sweep
import DGamma.R285SweepSites

%default total
%unbound_implicits off

||| Every successful right physical slot is the immediate successor of
||| its left crossing. Original right slots are separately recorded, not
||| asserted consecutive or unified with another scheduler.
public export
0 r285SweepRightFollows :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> (run : R285Sweep role rightBlock fuel prior pending) ->
  map (\slot => Builtin.fst (Builtin.snd slot)) (r285SweepSites run) =
    map (\slot => S (Builtin.fst slot)) (r285SweepSites run)
r285SweepRightFollows R285FuelEnd = Refl
r285SweepRightFollows (R285Blocked _ _ _) = Refl
r285SweepRightFollows (R285Advanced _ _ adjacent _ _ _ _ _ _ _ rest) =
  cong2 (::) adjacent (r285SweepRightFollows rest)
