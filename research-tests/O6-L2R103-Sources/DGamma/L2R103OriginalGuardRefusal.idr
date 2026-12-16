module DGamma.L2R103OriginalGuardRefusal

import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R3ForcedClosure
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth

%default total
%unbound_implicits off

||| Forcing is checked first at the actual Root ordinal. A phase veto
||| records that forcing passed but the whole original phase scan failed.
public export
data OriginalGuardRefusal : {a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> Transitions a z -> Nat -> Type where
  OriginalNotForced : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 tape : Transitions a z} -> {0 slot : Nat} ->
    (0 negative : Not (ForcedOnTrace ne ke (nativeTrailOfChain tape) slot)) ->
    OriginalGuardRefusal ne ke tape slot
  OriginalPhaseVeto : {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} ->
    {0 ne : DecEq Nat} -> {0 ke : DecEq Bool} -> {0 tape : Transitions a z} -> {0 slot : Nat} ->
    (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain tape) slot) ->
    (0 negative : phaseScanOk ne ke (nativeTrailOfChain tape) = False) ->
    OriginalGuardRefusal ne ke tape slot
