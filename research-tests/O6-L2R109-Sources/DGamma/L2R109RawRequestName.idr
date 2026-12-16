module DGamma.L2R109RawRequestName

import Data.Maybe
import DGamma.Calculus

%default total
%unbound_implicits off

||| Forget the component, parent and tag only for raw insertion uniqueness.
public export
rawRequestName : {name, key, world, error : Type} -> {value : key -> Type} ->
  (Action name key value world error, RuleTag) -> Maybe name
rawRequestName (OInsert actor _ _, _) = Just actor
rawRequestName _ = Nothing
