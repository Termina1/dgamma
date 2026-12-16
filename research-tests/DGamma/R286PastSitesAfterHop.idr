module DGamma.R286PastSitesAfterHop

import Control.Relation
import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite

%default total
%unbound_implicits off

||| Lift the behind-pending property using precisely the certified hop's
||| stored append and singleton site. The new pending slot is the moved
||| left, one past the appended site; old sites stay strictly behind it.
public export
0 r286PastSitesAfterHop :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftAction, rightAction : Action name key value world error} ->
  {left : LocatedActionOccurrence leftAction (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightAction (cursorTrace prior)} ->
  (hop : R284CertifiedOA prior left right rightOwner) ->
  (moved : R284MovedLeftSite hop) ->
  All (\site => LT site (locatedActionOrdinal left)) (o19CrossingSites (cursorDerivation prior)) ->
  All (\site => LT site (locatedActionOrdinal (movedLeft moved)))
    (o19CrossingSites (cursorDerivation (nextCursor (DPair.fst hop))))
r286PastSitesAfterHop {prior} {left} (step ** (history, singleton, _, _)) moved old =
  replace {p = \bound => All (\site => LT site bound) (o19CrossingSites (cursorDerivation (nextCursor step)))}
    (sym (movedLeftAt moved))
    (replace {p = All (\site => LT site (S (locatedActionOrdinal left)))}
      (sym (trans (cong (\script => o19CrossingSites script) history)
        (trans (o19AppendFiniteSites (cursorDerivation prior) (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep step)))
          (cong (o19CrossingSites (cursorDerivation prior) ++) singleton))))
      (All.(++) (mapProperty lteSuccRight old) (reflexive :: [])))
