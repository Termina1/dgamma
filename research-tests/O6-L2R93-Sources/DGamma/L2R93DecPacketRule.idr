module DGamma.L2R93DecPacketRule

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R72RuleCode
import DGamma.L2R72RuleDecode
import DGamma.L2R72RuleCodeRoundTrip

%default total
%unbound_implicits off

||| Comparison on the finite tag code, independent of edge dictionaries.
export
decPacketRule : (observed, expected : RuleTag) -> Dec (observed = expected)
decPacketRule observed expected =
  case decEq @{fst fixtureDictionaries} (ruleCode observed) (ruleCode expected) of
    No different => No (\same => different (cong ruleCode same))
    Yes same => Yes (justInjective (trans (sym (ruleCodeRoundTrip observed))
      (trans (cong ruleDecode same) (ruleCodeRoundTrip expected))))
