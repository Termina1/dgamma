module DGamma.L2R25StableSchedule

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireSquare
import DGamma.L2R22ArbitraryGroup
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Fixed source-only delay class. The label is classified independently of
||| the root being selected; the child lookup and checked Retire are real.
public export
record StableDelay (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (owner : name) (eligible : name -> Type)
  (source, target : SystemState name key value world error) where
  constructor MkStableDelay
  childName : name
  childBefore : Fiber name key value world error
  0 childEligible : eligible childName
  0 childLookup : lookupFiber @{ne} childName (registry source) = Just childBefore
  0 childOwned : fiberParent childBefore = ChildOf owner
  0 delayValid : registryWellFormed @{ne} @{ke} source = True
  0 delayChecked : checkedApplyAction @{ne} @{ke} (ORetire childName) source = Just (ORetireTag, target)

public export
0 delayEdge : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {eligible : name -> Type} ->
  {source, end : SystemState name key value world error} ->
  StableDelay name key world error value ne ke owner eligible source end -> Transition source end
delayEdge {ne} {ke} delay = Fired ne ke (ORetire (childName delay)) ORetireTag (delayChecked delay)
