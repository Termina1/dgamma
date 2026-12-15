module DGamma.R250PairedRuleSite

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250RuleReadAt
import Data.Fin
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Match every physical right coordinate to a left coordinate with the
||| exact same checked action and tag. Positions in the common prefix are
||| fixed. This is a match of independent native evaluations, not a swap LTS.
public export
0 r250PairedRuleSite : (rightPosition : Nat) ->
  (leftPosition : Nat ** (r250RuleReadAt rightPosition (r250PairedTape True) = r250RuleReadAt leftPosition (r250PairedTape False),
    LT rightPosition 8 -> leftPosition = rightPosition))
r250PairedRuleSite Z = (0 ** (Refl, \within => Refl))
r250PairedRuleSite (S Z) = (1 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S Z)) = (2 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S (S Z))) = (3 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S (S (S Z)))) = (4 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S (S (S (S Z))))) = (5 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S (S (S (S (S Z)))))) = (6 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S (S (S (S (S (S Z))))))) = (7 ** (Refl, \within => Refl))
r250PairedRuleSite (S (S (S (S (S (S (S (S Z)))))))) = (10 ** (Refl, \within => void (LTEImpliesNotGT (lteAddRight {m = 0} 8) within)))
r250PairedRuleSite (S (S (S (S (S (S (S (S (S Z))))))))) = (11 ** (Refl, \within => void (LTEImpliesNotGT (lteAddRight {m = 1} 8) within)))
r250PairedRuleSite (S (S (S (S (S (S (S (S (S (S Z)))))))))) = (8 ** (Refl, \within => void (LTEImpliesNotGT (lteAddRight {m = 2} 8) within)))
r250PairedRuleSite (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) = (9 ** (Refl, \within => void (LTEImpliesNotGT (lteAddRight {m = 3} 8) within)))
r250PairedRuleSite (S (S (S (S (S (S (S (S (S (S (S (S farther)))))))))))) = ((S (S (S (S (S (S (S (S (S (S (S (S farther)))))))))))) ** (Refl, \within => Refl))
