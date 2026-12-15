module DGamma.L2R66RosterErase

import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Drop the first matching declared row, as native deletion does. This
||| edits an observation only; it is not an executable registry update.
public export
rosterErase : {name, key : Type} -> (ne : DecEq name) -> name ->
  List (name, List key) -> List (name, List key)
rosterErase ne wanted [] = []
rosterErase ne wanted ((actor, keys) :: rest) =
  case decEq @{ne} wanted actor of
    Yes _ => rest
    No _ => (actor, keys) :: rosterErase ne wanted rest
