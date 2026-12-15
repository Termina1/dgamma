module DGamma.L2R75CheckedReplay

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| A successful replay is a witnessed tape over real checked states.
||| Native signatures are verified in order, not compared by component Eq.
public export
record CheckedReplay {name, key, world, error : Type} {value : key -> Type}
  (source : SystemState name key value world error) (requests : List (Action name key value world error, RuleTag)) where
  constructor MkCheckedReplay
  replayedEnd : SystemState name key value world error
  replayedTape : Transitions source replayedEnd
  replayedTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value replayedTape
  0 replayedRequests : nativeRequests replayedTape = requests
