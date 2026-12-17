module DGamma.L2R60NoProvisionRead

import Data.List
import Data.List.Elem
import DGamma.Coeffects
import DGamma.Calculus

%default total
%unbound_implicits off

||| Empty declarations force an empty runtime table, even when supplied
||| with the restriction of an arbitrary origin table.
export
0 noProvisionReadsEmpty : {key : Type} -> {value : key -> Type} ->
  (table : OwnedTable key value (MkCoeffectSpec [] UniqueNil)) -> ownedValues table = emptyContext
noProvisionReadsEmpty (MkOwnedTable (MkCoeffectContext [] UniqueNil) _) = Refl
noProvisionReadsEmpty (MkOwnedTable (MkCoeffectContext (Bind key v :: rest) _) confines) =
  void (uninhabited (confines key Here))
