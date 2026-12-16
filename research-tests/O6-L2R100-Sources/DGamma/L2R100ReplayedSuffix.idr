module DGamma.L2R100ReplayedSuffix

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
record ReplayedSuffix {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String}
    (0 old : Transitions a z) (0 current : SystemState Nat Bool (\_ => Unit) Unit String) where
  constructor MkReplayedSuffix
  suffixDestination : SystemState Nat Bool (\_ => Unit) Unit String
  suffixTape : Transitions current suffixDestination
  0 suffixOrderedSnapshot : runtimeSnapshot z = runtimeSnapshot suffixDestination
  0 suffixDestinationValid : (ne : DecEq Nat) -> (ke : DecEq Bool) -> registryWellFormed @{ne} @{ke} suffixDestination = True
  0 suffixSameWord : nativeRequests old = nativeRequests suffixTape
  0 suffixSameCount : transitionCount old = transitionCount suffixTape
  0 suffixSameExternal : (observe : DecEq Nat) -> SameExternalOrchestration observe old suffixTape
