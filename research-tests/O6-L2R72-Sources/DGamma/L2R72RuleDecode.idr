module DGamma.L2R72RuleDecode

import Data.Maybe
import DGamma.Calculus

%default total
%unbound_implicits off

||| Outside the native code range, return no tag.
public export
ruleDecode : Nat -> Maybe RuleTag
ruleDecode 0 = Just OInsertTag
ruleDecode 1 = Just ORetireTag
ruleDecode 2 = Just ORemoveTag
ruleDecode 3 = Just LBeginTag
ruleDecode 4 = Just LIterTag
ruleDecode 5 = Just LFinishTag
ruleDecode 6 = Just LDivertTag
ruleDecode 7 = Just LRaiseTag
ruleDecode 8 = Just LLeaveTag
ruleDecode 9 = Just LUnloadTag
ruleDecode (S (S (S (S (S (S (S (S (S (S _)))))))))) = Nothing
