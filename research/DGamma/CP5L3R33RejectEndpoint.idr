module DGamma.CP5L3R33RejectEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7FixtureKey
import DGamma.Metatheory
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Refute any prospective endpoint at a fixed identity image of a present
||| unretired left child and a present retired right peer. Its result tree is
||| arbitrary; neither its live nor discarded lists enter the contradiction.
public export
0 l3r33RejectEndpoint :
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState Nat Void (const Unit) Unit Void} ->
  {left : Transitions leftFirst leftEnd} -> {right : Transitions rightFirst rightEnd} ->
  {history : RegistrationGenerationBijection Nat} ->
  {tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) history left right} ->
  (child : Nat) ->
  (0 bitsL : map retired (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} child (registry leftEnd)) = Just False) ->
  (0 bitsR : map retired (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} child (registry rightEnd)) = Just True) ->
  Not (SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) tree identityNameBijection)
l3r33RejectEndpoint {leftEnd} {rightEnd} child bitsL bitsR result =
  case endpointFiberDisposition (controlsModuloVestigial result child) of
    Left regular => ordinary regular bitsL bitsR
    Right (Left (vestigial, _)) => different (trans (sym bitsL)
      (trans (cong (map retired) (vestigialFiberPresent vestigial)) (cong Just (vestigialRetired vestigial))))
    Right (Right (Left (absent, _))) => nothingIsNotJust (trans (sym (cong (map retired) absent)) bitsL)
    Right (Right (Right (vestigial, _))) => different (trans (sym bitsL)
      (trans (cong (map retired) (vestigialFiberPresent vestigial)) (cong Just (vestigialRetired vestigial))))
  where
    0 different : Just False = Just True -> Void
    different Refl impossible

    0 ordinary : {observedL, observedR : Maybe (Fiber Nat Void (const Unit) Unit Void)} ->
      MaybeFiberRelatedBy (identityNameBijection {name = Nat}) observedL observedR ->
      map retired observedL = Just False -> map retired observedR = Just True -> Void
    ordinary RenamedAbsent absent _ = nothingIsNotJust absent
    ordinary (RenamedPresent (RenamedFibers _ _ _ _ _ _ _ _ _ same _)) haveLeft haveRight =
      different (trans (sym haveLeft) (trans (cong Just same) haveRight))
