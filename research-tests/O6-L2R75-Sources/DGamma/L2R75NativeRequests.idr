module DGamma.L2R75NativeRequests

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement

%default total
%unbound_implicits off

||| Full native signatures, including Finish rather than just LAdvance.
||| This projection is a request source, never evidence of replay success.
public export
nativeRequests : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} -> Transitions first last -> List (Action name key value world error, RuleTag)
nativeRequests NoTransitions = []
nativeRequests (MoreTransitions (Fired ne ke action tag checked) rest) = (action, tag) :: nativeRequests rest
