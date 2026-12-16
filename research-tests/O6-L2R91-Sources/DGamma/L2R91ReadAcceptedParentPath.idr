module DGamma.L2R91ReadAcceptedParentPath

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R91AcceptedParentPath

%default total
%unbound_implicits off

||| Expose the successful native parent walk. All discarded branches are
||| contradicted by the supplied observation that this very check passed.
export
0 readAcceptedParentPath : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cells : Registry name key value world error) ->
  (fuel : Nat) -> (seen : List name) -> (current : name) ->
  (0 accepted : parentChainInvariant @{ne} {name} {key} {world} {error} {value} fuel seen current cells = True) ->
  AcceptedParentPath {name} {key} {world} {error} {value} ne cells fuel seen current
readAcceptedParentPath ne cells Z seen current accepted = void (absurd accepted)
readAcceptedParentPath {name} {key} {world} {error} {value} ne cells (S fuel) seen current accepted =
  observeRow (lookupFiber @{ne} {name} {key} {world} {error} {value} current cells) Refl
  where
    0 native : Bool
    native = parentChainInvariant @{ne} {name} {key} {world} {error} {value} (S fuel) seen current cells

    0 child : (row : Fiber name key value world error) -> (parent : name) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} current cells = Just row) ->
      (0 relation : fiberParent row = ChildOf parent) -> (repeated : Bool) ->
      (0 observed : elemDec @{ne} parent seen = repeated) ->
      AcceptedParentPath {name} {key} {world} {error} {value} ne cells (S fuel) seen current
    child row parent found relation True observed = void (absurd (trans (sym rejected) accepted))
      where
        0 rejected : native = False
        rejected = rewrite found in rewrite relation in rewrite observed in Refl
    child row parent found relation False observed = PathChild row parent found relation observed
      (readAcceptedParentPath ne cells fuel (parent :: seen) parent (trans (sym descended) accepted))
      where
        0 descended : native = parentChainInvariant @{ne} {name} {key} {world} {error} {value} fuel (parent :: seen) parent cells
        descended = rewrite found in rewrite relation in rewrite observed in Refl

    0 observeParent : (row : Fiber name key value world error) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} current cells = Just row) ->
      (parent : Parent name) -> (0 relation : fiberParent row = parent) ->
      AcceptedParentPath {name} {key} {world} {error} {value} ne cells (S fuel) seen current
    observeParent row found Root relation = PathRoot row found relation
    observeParent row found (ChildOf parent) relation = child row parent found relation (elemDec @{ne} parent seen) Refl

    0 observeRow : (result : Maybe (Fiber name key value world error)) ->
      (0 found : lookupFiber @{ne} {name} {key} {world} {error} {value} current cells = result) ->
      AcceptedParentPath {name} {key} {world} {error} {value} ne cells (S fuel) seen current
    observeRow Nothing found = void (absurd (trans (sym rejected) accepted))
      where
        0 rejected : native = False
        rejected = rewrite found in Refl
    observeRow (Just row) found = observeParent row found (fiberParent row) Refl
