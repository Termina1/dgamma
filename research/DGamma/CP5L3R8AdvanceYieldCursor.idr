module DGamma.CP5L3R8AdvanceYieldCursor

import DGamma.Calculus
import Data.List

%default total
%unbound_implicits off

||| Only a successful L-Iter consumes one entry and remains Reloading.
public export
l3r8AdvanceYieldCursor : RuleTag -> Maybe (List (Maybe Nat), List (Maybe Nat)) ->
  Maybe (List (Maybe Nat), List (Maybe Nat))
l3r8AdvanceYieldCursor LIterTag (Just (fullWord, _ :: remaining)) = Just (fullWord, remaining)
l3r8AdvanceYieldCursor LIterTag (Just (_, [])) = Nothing
l3r8AdvanceYieldCursor LIterTag Nothing = Nothing
l3r8AdvanceYieldCursor OInsertTag _ = Nothing
l3r8AdvanceYieldCursor ORetireTag _ = Nothing
l3r8AdvanceYieldCursor ORemoveTag _ = Nothing
l3r8AdvanceYieldCursor LBeginTag _ = Nothing
l3r8AdvanceYieldCursor LFinishTag _ = Nothing
l3r8AdvanceYieldCursor LRaiseTag _ = Nothing
l3r8AdvanceYieldCursor LDivertTag _ = Nothing
l3r8AdvanceYieldCursor LLeaveTag _ = Nothing
l3r8AdvanceYieldCursor LUnloadTag _ = Nothing
