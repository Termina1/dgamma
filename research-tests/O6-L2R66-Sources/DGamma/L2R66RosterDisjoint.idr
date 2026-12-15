module DGamma.L2R66RosterDisjoint

import Data.List
import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Native single-source admission compares declarations, regardless of
||| lifecycle activity or the current installed keys.
public export
rosterDisjoint : {name, key : Type} -> (ke : DecEq key) -> List key -> List (name, List key) -> Bool
rosterDisjoint ke claim [] = True
rosterDisjoint ke claim ((_, keys) :: rest) =
  not (any (\k => elemDec @{ke} k keys) claim) && rosterDisjoint ke claim rest
