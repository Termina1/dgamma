module DGamma.R250PairedChildPlacement

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.R250NativeSupportEdge

%default total
%unbound_implicits off

||| The actual endpoint child row has a fresh native birth strictly before
||| every lifecycle request of its owner. This is the dependent child
||| placement clause, without needing to guess a row or choose an order.
public export
0 r250PairedChildPlacement : (side : Bool) -> (actor, parent : Nat) ->
  (row : Fiber Nat R45Key R45Value Unit String) ->
  lookupFiber @{r45NameEq} actor (registry (r250Cut 12)) = Just row -> fiberParent row = ChildOf parent ->
  (component : Component R45Key R45Value Unit String **
    birth : LocatedGeneratedRegistration actor parent component (r250PairedTape side) **
    (lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
      @{r45NameEq} actor (registry (registrationBefore birth)) = Nothing,
     (action : Action Nat R45Key R45Value Unit String) ->
     (lifecycle : LocatedActionOccurrence action (r250PairedTape side)) ->
     isLifecycleAction action = True -> actionOwner action = actor ->
     LT (registrationOrdinal birth) (locatedActionOrdinal lifecycle)))
r250PairedChildPlacement side actor parent row found child =
  materialize actor parent
    (fst (r250NativeSupportEdge {lower = parent} {upper = actor} (SupportParent (MkParentSupportEdge row found child))))
    (snd (r250NativeSupportEdge {lower = parent} {upper = actor} (SupportParent (MkParentSupportEdge row found child))))
  where
    0 later : (ordinal : Nat) -> (action : Action Nat R45Key R45Value Unit String) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape side) = Just action ->
      isLifecycleAction action = True -> actionOwner action = 3 -> LT 4 ordinal
    later Z action read life owned =
      case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S Z) action read life owned =
      case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S (S Z)) action read life owned =
      case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S (S (S Z))) action read life owned =
      case trans (cong actionOwner (justInjective read)) owned of Refl impossible
    later (S (S (S (S Z)))) action read life owned =
      case trans (cong isLifecycleAction (justInjective read)) life of Refl impossible
    later (S (S (S (S (S offset))))) action read life owned = LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))

    0 materialize : (selected, owner : Nat) -> owner = 0 -> selected = 3 ->
      (component : Component R45Key R45Value Unit String **
       birth : LocatedGeneratedRegistration selected owner component (r250PairedTape side) **
       (lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
          @{r45NameEq} selected (registry (registrationBefore birth)) = Nothing,
        (action : Action Nat R45Key R45Value Unit String) ->
        (lifecycle : LocatedActionOccurrence action (r250PairedTape side)) ->
        isLifecycleAction action = True -> actionOwner action = selected ->
        LT (registrationOrdinal birth) (locatedActionOrdinal lifecycle)))
    materialize _ _ Refl Refl = (r45Child ** fst (r250PairedBirth side) **
      (Refl, \action, lifecycle, life, owned => later (locatedActionOrdinal lifecycle) action
        (rawClosingActionAtLocated Nat R45Key Unit String R45Value (r250PairedTape side) action lifecycle) life owned))
