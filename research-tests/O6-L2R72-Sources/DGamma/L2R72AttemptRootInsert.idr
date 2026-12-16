module DGamma.L2R72AttemptRootInsert

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R72CheckedAt
import DGamma.L2R72CheckedInsertTag
import DGamma.L2R72EvaluateCheckedAt
import DGamma.L2R72RootInsertTrial

%default total
%unbound_implicits off

||| Inspect the registry before running the native checked Insert.
||| No declaration-freedom proof is converted into name freshness.
export
attemptRootInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) ->
  (comp : Component key value world error) -> (before : SystemState name key value world error) ->
  RootInsertTrial ne ke root comp before
attemptRootInsert {name} {key} {world} {error} {value} ne ke root comp before =
  observe (lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before)) Refl
  where
    observe : (seen : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber {name} {key} {world} {error} {value} @{ne} root (registry before) = seen) ->
      RootInsertTrial ne ke root comp before
    observe (Just row) found = RootAlreadyPresent {ne} {ke} {root} {comp} {before} row found
    observe Nothing absent =
      case evaluateCheckedAt ne ke (OInsert root Root comp) before of
        Left rejected => RootCheckRejected {ne} {ke} {root} {comp} {before} absent rejected
        Right (MkCheckedAt tag after actual) => RootCheckAccepted {ne} {ke} {root} {comp} {before} after absent
          (trans actual (cong (\t => Just (t, after)) (checkedInsertTag ne ke root Root comp before after tag actual)))
