module DGamma.CP5L3R14CertifyRetirePlan

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R9DecideRetireAction
import DGamma.CP5L3R14DecideRecoveryActor
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R14RecoveryActorSound
import DGamma.CP5L3R14RetirePlan
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Reify a successful scan on the actual native suffix. Every edge passed
||| before retirement excludes all four CP3 ParentRecoveryStep forms.
public export
0 l3r14CertifyRetirePlan : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (nameEq : DecEq name) -> (parent, child : name) -> (suffix : Transitions first end) ->
  (site : Nat) -> l3r14RetirePlan nameEq parent child suffix = Just site ->
  ChildRetiresBeforeRecovery parent child suffix
l3r14CertifyRetirePlan nameEq parent child NoTransitions site Refl impossible
l3r14CertifyRetirePlan nameEq parent child (MoreTransitions edge rest) site observed =
  retire (\at, exact => l3r14CertifyRetirePlan nameEq parent child rest at exact)
    (l3r9DecideRetireAction nameEq child (transitionAction edge)) Refl
  where
    0 retire : ((at : Nat) -> l3r14RetirePlan nameEq parent child rest = Just at ->
        ChildRetiresBeforeRecovery parent child rest) ->
      (decision : Dec (transitionAction edge = ORetire child)) ->
      l3r9DecideRetireAction nameEq child (transitionAction edge) = decision ->
      ChildRetiresBeforeRecovery parent child (MoreTransitions edge rest)
    retire continue (Yes here) same = ChildRetiresNow edge rest here
    retire continue (No different) same = recover
      (l3r14DecideRecoveryActor nameEq (l3r14RecoveryActor (transitionAction edge) (transitionTag edge)) parent) Refl
      where
        0 recover : (decision : Dec (l3r14RecoveryActor (transitionAction edge) (transitionTag edge) = Just parent)) ->
          l3r14DecideRecoveryActor nameEq (l3r14RecoveryActor (transitionAction edge) (transitionTag edge)) parent = decision ->
          ChildRetiresBeforeRecovery parent child (MoreTransitions edge rest)
        recover (Yes found) actual = void (nothingIsNotJust
          (trans (sym (rewrite same in rewrite actual in Refl)) observed))
        recover (No missing) actual = finish (l3r14RetirePlan nameEq parent child rest) Refl
          where
            0 finish : (result : Maybe Nat) -> l3r14RetirePlan nameEq parent child rest = result ->
              ChildRetiresBeforeRecovery parent child (MoreTransitions edge rest)
            finish Nothing exact = void (nothingIsNotJust
              (trans (sym (rewrite same in rewrite actual in rewrite exact in Refl)) observed))
            finish (Just at) exact = ChildRetiresLater edge rest
              (\recovers => missing (l3r14RecoveryActorSound edge recovers)) (continue at exact)
