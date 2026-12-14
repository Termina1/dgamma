module DGamma.R246ReachedContinuation

import DGamma.Calculus
import DGamma.CP3
import DGamma.R222SerialCheckedReplay

%default total
%unbound_implicits off

||| A measured continuation on one actual tape, with exact indexed prefix
||| and suffix values. Equality of the request word is deliberately weaker
||| than equality of the original and replayed suffix tapes.
public export
record R246ReachedContinuation
  (name, key, world, error : Type) (value : key -> Type)
  {initial, final : SystemState name key value world error}
  (reached : Transitions initial final) (start : Nat)
  (requests : List (Action name key value world error)) where
  constructor MkR246ReachedContinuation
  continuationCut : SystemState name key value world error
  continuationPrefix : Transitions initial continuationCut
  continuationTape : Transitions continuationCut final
  0 continuationExact : appendTransitions continuationPrefix continuationTape = reached
  0 continuationStart : transitionCount continuationPrefix = start
  0 continuationWord : macroNativeWord continuationTape = requests
