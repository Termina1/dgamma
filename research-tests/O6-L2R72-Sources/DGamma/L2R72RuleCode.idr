module DGamma.L2R72RuleCode

import Data.Maybe
import DGamma.Calculus

%default total
%unbound_implicits off

||| Stable internal codes for comparing the finite native rule tags.
public export
ruleCode : RuleTag -> Nat
ruleCode OInsertTag = 0
ruleCode ORetireTag = 1
ruleCode ORemoveTag = 2
ruleCode LBeginTag = 3
ruleCode LIterTag = 4
ruleCode LFinishTag = 5
ruleCode LDivertTag = 6
ruleCode LRaiseTag = 7
ruleCode LLeaveTag = 8
ruleCode LUnloadTag = 9
