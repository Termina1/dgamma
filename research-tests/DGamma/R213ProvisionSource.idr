module DGamma.R213ProvisionSource

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| False: a bare left actor and an attached right actor. True: the left
||| actor also really yields and retires a child, releases ServiceA, admits
||| its own forced root, and removes that root before the right block opens.
||| These are two prospective words: only licensed native spines certify them.
public export
r213Word : Bool -> List (Action Nat ToyKey ToyValue ToyRuntime String, RuleTag)
r213Word both =
  [(OInsert 4 Root (if both then r174ProvisionParent else MkComponent toyEmptySpec toyEmptySpec []), OInsertTag),
   (OInsert 0 Root r174ProvisionParent, OInsertTag)] ++
  (if both then
    [(LBegin 4, LBeginTag), (OInsert 5 (ChildOf 4) providerComponent, OInsertTag),
     (ORetire 5, ORetireTag), (LAdvance 4, LFinishTag), (ORemove 5, ORemoveTag),
     (OInsert 6 Root providerComponent, OInsertTag), (ORetire 6, ORetireTag), (ORemove 6, ORemoveTag)]
   else [(LBegin 4, LBeginTag), (LAdvance 4, LFinishTag)]) ++
  [(LBegin 0, LBeginTag), (OInsert 1 (ChildOf 0) providerComponent, OInsertTag),
   (ORetire 1, ORetireTag), (LAdvance 0, LFinishTag), (ORemove 1, ORemoveTag),
   (OInsert 2 Root providerComponent, OInsertTag), (ORetire 2, ORetireTag), (ORemove 2, ORemoveTag)]
