module DGamma.CP5CanonicalTransientCommonReplay

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Statement with arbitrary reached targets on both sides. Even allowing
||| different generated names in the purported common output cannot reconcile
||| a root with a generated claimant of the fixed external parent 0.
export
0 noCommonTransientReplayWord : (protocol : RegistrationProtocol Bool (const Unit) Unit Unit) ->
  {leftFinal, rightFinal : TransientState} ->
  {left : Transitions transientStart leftFinal} -> {right : Transitions transientStart rightFinal} ->
  FiniteAdjacentSwapDerivation Nat Bool Unit Unit (const Unit) protocol transientNames transientKeys
    (certifiedTrace (transientTape False)) left ->
  FiniteAdjacentSwapDerivation Nat Bool Unit Unit (const Unit) protocol transientNames transientKeys
    (certifiedTrace (transientTape True)) right ->
  Not (birthRoles transientNames transientKeys 0 False left = birthRoles transientNames transientKeys 0 False right)
noCommonTransientReplayWord protocol leftRoute rightRoute common = conflict
  (trans (sym sourceBirthRoles) (trans (keyedLabelInvariant False (birthRole transientNames 0) leftRoute)
    (trans common (trans (sym (keyedLabelInvariant False (birthRole transientNames 0) rightRoute)) packedBirthRoles))))
  where
    0 conflict : [False, True, False] = [True, False, False] -> Void
    conflict Refl impossible
