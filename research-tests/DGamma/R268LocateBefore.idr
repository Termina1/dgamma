module DGamma.R268LocateBefore

import Control.Relation
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R239PhysicalTail

%default total
%unbound_implicits off

||| Select an actual intervening edge using only an ordinal strictly
||| before a measured site. No expected action or rule is supplied.
public export
0 r268LocateBefore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {later : Nat} ->
  (at : Nat) -> LT at later -> R239MeasuredSite request tag later tape ->
  O19OccurrenceAt name key world error value tape at
r268LocateBefore tape at earlier site = o19SelectOrdinal tape at
  (transitive earlier (lteSuccLeft (replace {p = \index => LT index (transitionCount tape)}
    (actualOrdinal site) (o19LocatedOrdinalBound (actualOccurrence site)))))
