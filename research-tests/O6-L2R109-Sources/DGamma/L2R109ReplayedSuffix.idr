module DGamma.L2R109ReplayedSuffix

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R75NativeRequests

%default total
%unbound_implicits off

||| Completed replay of the original-only grammar. The actual tape and
||| endpoint are returned; each correspondence field is erased.
public export
record ReplayedSuffix {name, key, world, error : Type} {value : key -> Type}
    {0 a, z : SystemState name key value world error}
    (0 old : Transitions a z) (0 current : SystemState name key value world error) where
  constructor MkReplayedSuffix
  suffixDestination : SystemState name key value world error
  suffixTape : Transitions current suffixDestination
  suffixAvailability : DGamma.CP3.AvailabilityTrace name key world error value suffixTape
  0 suffixOrderedSnapshot : runtimeSnapshot z = runtimeSnapshot suffixDestination
  0 suffixDestinationValid : (ne : DecEq name) -> (ke : DecEq key) -> registryWellFormed @{ne} @{ke} suffixDestination = True
  0 suffixSameWord : nativeRequests old = nativeRequests suffixTape
  0 suffixSameCount : transitionCount old = transitionCount suffixTape
  0 suffixSameExternal : (observe : DecEq name) -> SameExternalOrchestration observe old suffixTape
