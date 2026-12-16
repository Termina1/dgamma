module DGamma.L2R71RootCutPrecheck

import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3

%default total
%unbound_implicits off

||| Executable physical precheck at a strict earlier cut of this birth's
||| actual prefix. A positive result is NOT an insertion, an ATTACH license,
||| an endpoint square or a proof that later phases survive a core split.
export
rootCutPrecheck : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  (earlier : Nat) -> (0 strict : LT earlier (locatedActionOrdinal birth)) ->
  Dec (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier trail = True)
rootCutPrecheck {name} {key} {world} {error} {value} ne ke root comp birth trail earlier strict =
  decEq @{the (DecEq Bool) %search} (DGamma.CP3.rootCutCompatible name key world error value ne ke comp earlier trail) True
