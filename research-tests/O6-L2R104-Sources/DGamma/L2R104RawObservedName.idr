module DGamma.L2R104RawObservedName

import Data.Maybe
import DGamma.Calculus

%default total
%unbound_implicits off

public export
rawObservedName : {name, key, world, error : Type} -> {value : key -> Type} ->
  Maybe (Action name key value world error) -> Maybe name
rawObservedName (Just (OInsert n _ _)) = Just n
rawObservedName _ = Nothing
