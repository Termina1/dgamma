module DGamma.L2R25StableCompact

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Stronger than a scalar zero: literal contiguous birth prefix, followed
||| only by the actual residual retirements (which may be non-empty).
public export
data CompactStable : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
  {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {n : Nat} ->
  {trace : Transitions first last} -> StableSchedule ne ke owner eligible base n trace -> Type where
  CompactDelayTail : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
    {initial, boundary, first, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} ->
    {trace : Transitions first last} -> (tail : StableSchedule ne ke owner eligible base 0 trace) -> CompactStable tail
  CompactKeepBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} -> {n : Nat} ->
    {initial, boundary, first, mid, last : SystemState name key value world error} -> {history : Transitions initial boundary} ->
    {base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history} -> {rest : Transitions mid last} ->
    (root : name) -> (comp : Component key value world error) ->
    (0 checked : checkedApplyAction @{ne} @{ke} (OInsert root Root comp) first = Just (OInsertTag, mid)) ->
    (0 noRelease : (b : Nat) -> scanReleaseOrdinals ne ke comp 0 b base = []) ->
    (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
    (tail : StableSchedule ne ke owner eligible base n rest) -> CompactStable tail ->
    CompactStable (StableBirth {first} {mid} root comp checked noRelease foreign separate tail)

||| Constructed compact terminal and the path reaching THAT terminal.
public export
record StableCompaction (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  {initial, boundary, first, oldEnd : SystemState name key value world error} {history : Transitions initial boundary}
  (base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value history)
  (n : Nat) {old : Transitions first oldEnd} (source : StableSchedule ne ke owner eligible base n old) where
  constructor MkStableCompaction
  compactEnd : SystemState name key value world error
  compactTrace : Transitions first compactEnd
  compactSchedule : StableSchedule ne ke owner eligible base n compactTrace
  compactShape : CompactStable compactSchedule
  compactMotion : StableMotion source compactSchedule
