module DGamma.L2R112DiscoverRawChild

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R75NativeRequests
import DGamma.L2R104ActionWordAtLocated
import DGamma.L2R104LocateActionWord
import DGamma.L2R104NativeActionWord
import DGamma.L2R104WordAt
import DGamma.L2R112ChildSite
import DGamma.L2R112ChildTapeSearch
import DGamma.L2R112ChildWordSearch
import DGamma.L2R112ScanChildWord

%default total
%unbound_implicits off

||| Read the checked tape, not a catalog of compatible roots. Neither
||| discovery branch runs a trial or changes any checked edge.
export
discoverRawChild : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nd : DecEq name) -> (child : name) -> {0 a, z : SystemState name key value world error} ->
  (tape : Transitions a z) -> ChildTapeSearch child tape
discoverRawChild nd child tape = case scanChildWord nd child (nativeActionWord tape) of
  WordHasChild slot parent payload read => TapeHasChild slot (located slot parent payload read)
  WordLacksChild absent => TapeLacksChild (\parent, payload, site =>
    absent (locatedActionOrdinal site) parent payload (actionWordAtLocated (OInsert child parent payload) site))
  where
    0 located : (slot : Nat) -> (parent : Parent name) -> (payload : Component key value world error) ->
      (0 read : wordAt slot (nativeActionWord tape) = Just (OInsert child parent payload)) -> ChildSite tape child slot
    located slot parent payload read = case locateActionWord tape (OInsert child parent payload) slot read of
      (site ** exact) => AtChildBirth parent payload site exact
