module DGamma.L2R106DiscoverRawFive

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
import DGamma.L2R106FoundFive
import DGamma.L2R106NoRawFive
import DGamma.L2R106FiveWordSearch
import DGamma.L2R106ScanFiveWord
import DGamma.L2R106FiveTapeSearch

%default total
%unbound_implicits off

||| Find an actual raw Five in the original checked tape, or certify that
||| any allegedly located raw Five edge contradicts its own word readback.
export
discoverRawFive : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (tape : Transitions a z) -> FiveTapeSearch tape
discoverRawFive tape = case scanFiveWord (nativeActionWord tape) of
  WordHasFive slot parent payload read => TapeHasFive slot (located slot parent payload read)
  WordLacksFive absent => TapeLacksFive (\parent, payload, site =>
    absent (locatedActionOrdinal site) parent payload (actionWordAtLocated (OInsert 5 parent payload) site))
  where
    0 located : (slot : Nat) -> (parent : Parent Nat) -> (payload : Component Bool (\_ => Unit) Unit String) ->
      (0 read : wordAt slot (nativeActionWord tape) = Just (OInsert 5 parent payload)) ->
      FoundFive tape slot
    located slot parent payload read = case locateActionWord tape (OInsert 5 parent payload) slot read of
      (site ** exact) => MkFoundFive parent payload site exact
