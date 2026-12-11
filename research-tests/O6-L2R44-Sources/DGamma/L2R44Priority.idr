module DGamma.L2R44Priority

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Distinct
import DGamma.L2R42RosterOrder
import DGamma.L2R42NormalWord
import DGamma.L2R42PhaseTriple

%default total
%unbound_implicits off

||| Inspect each actor in the supplied search order. Successful payloads
||| are indexed by the very actor passed to the source probe.
public export
firstSupported : {payload : Nat -> Type} -> ((actor : Nat) -> Maybe (payload actor)) ->
  List Nat -> Maybe (DPair Nat payload)
firstSupported probe [] = Nothing
firstSupported probe (head :: tail) = case probe head of
  Nothing => firstSupported probe tail
  Just support => Just (head ** support)
