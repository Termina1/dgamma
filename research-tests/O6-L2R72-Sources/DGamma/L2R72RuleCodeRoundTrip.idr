module DGamma.L2R72RuleCodeRoundTrip

import Data.Maybe
import DGamma.Calculus
import DGamma.L2R72RuleCode
import DGamma.L2R72RuleDecode

%default total
%unbound_implicits off

||| Injectivity follows through this executable decoder.
export
0 ruleCodeRoundTrip : (tag : RuleTag) -> ruleDecode (ruleCode tag) = Just tag
ruleCodeRoundTrip OInsertTag = Refl
ruleCodeRoundTrip ORetireTag = Refl
ruleCodeRoundTrip ORemoveTag = Refl
ruleCodeRoundTrip LBeginTag = Refl
ruleCodeRoundTrip LIterTag = Refl
ruleCodeRoundTrip LFinishTag = Refl
ruleCodeRoundTrip LDivertTag = Refl
ruleCodeRoundTrip LRaiseTag = Refl
ruleCodeRoundTrip LLeaveTag = Refl
ruleCodeRoundTrip LUnloadTag = Refl
