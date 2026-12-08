module DGamma.L2R24Lifetime

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionSelectedOwn
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Presence and immutable registration metadata; neither the owned table nor
||| the (possibly function-valued) run-time lifecycle is returned.
public export
declarationView : {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Fiber name key value world error) -> Maybe (Parent name, Component key value world error)
declarationView Nothing = Nothing
declarationView (Just fiber) = Just (fiberParent fiber, fiberComponent fiber)

public export
declarationAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> SystemState name key value world error -> Maybe (Parent name, Component key value world error)
declarationAt {name} {key} {world} {error} {value} observer actor source =
  declarationView (lookupFiber {name} {key} {world} {error} {value} @{observer} actor (registry source))
