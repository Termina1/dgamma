module DGamma.L2R66RosterHasName

import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow registry lookup's deciding dictionary and its physical order.
public export
rosterHasName : {name, key : Type} -> (ne : DecEq name) -> name -> List (name, List key) -> Bool
rosterHasName ne wanted [] = False
rosterHasName ne wanted ((actor, _) :: rest) =
  case decEq @{ne} wanted actor of
    Yes _ => True
    No _ => rosterHasName ne wanted rest
