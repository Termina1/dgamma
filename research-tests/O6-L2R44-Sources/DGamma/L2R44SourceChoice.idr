module DGamma.L2R44SourceChoice

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R42Anchor
import DGamma.L2R42NormalLaws
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R44Priority

%default total
%unbound_implicits off

||| A physical source binding and a key shared with the fixed first
||| root. Only the key is runtime data; the binding is proof evidence.
public export
record SourceOverlap {key, world, error : Type} {value : key -> Type}
  (ne : DecEq Nat) (source : Registry Nat key value world error)
  (root : Component key value world error) (actor : Nat) where
  constructor MkSourceOverlap
  sharedKey : key
  0 sourceFiber : Fiber Nat key value world error
  0 lookupFound : lookupFiber @{ne} actor source = Just sourceFiber
  0 provisionOfActor : Elem sharedKey (dependencies (componentProvisions (fiberComponent sourceFiber)))
  0 provisionOfRoot : Elem sharedKey (dependencies (componentProvisions root))
