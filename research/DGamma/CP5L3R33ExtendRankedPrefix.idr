module DGamma.CP5L3R33ExtendRankedPrefix

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend discipline by the actual checked prefix with no generated birth.
||| Root ranks come from the supplied provenance plan, not a closed scan.
public export
0 l3r33ExtendRankedPrefix : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, cut, end : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {prior : Transitions first cut} -> {suffix : Transitions cut end} ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  L3R7CheckedWord nameEq keyEq ops prior ->
  All (\action => (isGeneratedRegistrationAction action = False,
    (state : SystemState Nat Void (const Unit) Unit Void) -> RegistrationStepProvenance protocol nameEq action state)) ops ->
  RegistrationDiscipline protocol nameEq suffix -> RegistrationDiscipline protocol nameEq (appendTransitions prior suffix)
l3r33ExtendRankedPrefix _ L3R7CheckedEnd [] final = final
l3r33ExtendRankedPrefix {first} {nameEq} {keyEq} {suffix} protocol
  (L3R7CheckedNext {middle} action tag checked _ tail native) ((notChild, rank) :: rest) final =
    RegistrationDisciplineStep (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked)
      (appendTransitions tail suffix) (liftStep action notChild (rank first))
      (l3r33ExtendRankedPrefix protocol native rest final)
  where
    0 liftStep : (op : Action Nat Void (const Unit) Unit Void) ->
      isGeneratedRegistrationAction op = False -> RegistrationStepProvenance protocol nameEq op first ->
      RegistrationStepDiscipline protocol nameEq op first (appendTransitions tail suffix)
    liftStep (OInsert _ Root _) _ ranked = ranked
    liftStep (OInsert _ (ChildOf _) _) Refl _ impossible
    liftStep (ORetire _) _ _ = ()
    liftStep (ORemove _) _ _ = ()
    liftStep (LBegin _) _ _ = ()
    liftStep (LAdvance _) _ _ = ()
    liftStep (LDivert _) _ _ = ()
    liftStep (LLeave _) _ _ = ()
    liftStep (LUnload _) _ _ = ()
