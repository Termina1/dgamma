module DGamma.L2R69StemOwnerRoles

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R27Program
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R32RouteBirths
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R66RootBirthNames
import DGamma.L2R69OwnerActionRole
import DGamma.L2R69RootlessCuts
import DGamma.Metatheory
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Origin Root0, its genuine Begin/Advance/Advance/Finish, and all
||| intervening child births and controls at their actual slots.
export
0 stemOwnerRoles : map ownerActionRole (chainWord (ownerRosterTape siblingParentStem)) =
  [Just (Left 0), Just (Right 0), Nothing, Just (Right 0), Nothing, Just (Right 0), Nothing, Just (Right 0), Nothing, Nothing]
stemOwnerRoles = trans (cong (\run => map ownerActionRole (chainWord run)) parentStemAsPrefix) Refl
