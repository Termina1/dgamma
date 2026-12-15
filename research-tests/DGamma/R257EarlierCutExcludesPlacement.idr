module DGamma.R257EarlierCutExcludesPlacement

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R257InteriorCutCompatible
import DGamma.R257InteriorWord
import DGamma.R257LocatedPrefixWord
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Refute earliest placement only at the given actual birth. The proof
||| computes compatibility on the very trail packaged by the supposed
||| placement, not on a substitute trail or an alternate schedule.
public export
0 r257EarlierCutExcludesPlacement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (component : Component key value world error) ->
  ((state : SystemState name key value world error) ->
    rootDeclaredProvisionsFree name key world error value keyEq component state = True) ->
  {first, stop : SystemState name key value world error} -> (tape : Transitions first stop) ->
  {root : name} -> (birth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  (earlier : Nat) -> LT earlier (locatedActionOrdinal birth) ->
  r257InteriorWord (drop earlier (take (locatedActionOrdinal birth) (o19ActionWord tape))) = True ->
  Not (EarliestAvailableRootBirth name key world error value nameEq keyEq tape root component birth)
r257EarlierCutExcludesPlacement nameEq keyEq component free tape birth earlier before interior assumed =
  uninhabited (trans (sym compatible) (noEarlierCompatibleRootCut assumed earlier before))
  where
    0 compatible : rootCutCompatible name key world error value nameEq keyEq component earlier (rootAvailabilityTrail assumed) = True
    compatible = r257InteriorCutCompatible nameEq keyEq component free (rootAvailabilityTrail assumed) earlier
      (lteSuccLeft before) (rewrite r257LocatedPrefixWord tape birth in interior)
