module DGamma.R213LeftAttachmentPassage

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Another single honest original: keep the complete left attached block
||| but end with the selected right core's child removal (no right tail).
||| This is built from literal native segments and the true right Begin.
public export
0 r213LeftOnlyPlan : LicensedActions r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (r213PairCut 0) (r213PairCut 15)
r213LeftOnlyPlan = licensedAppend r213PairPrefix
  (LicensedHead {next = r213PairCut 3} (LBegin 4) LBeginTag Refl ()
    (licensedAppend r213PairLeftCore (licensedAppend r213PairLeftTail
      (LicensedHead {next = r213PairCut 11} (LBegin 0) LBeginTag Refl () r213PairRightCore))))
