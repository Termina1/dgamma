module DGamma.L2R35OldLifeSites

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23ChainWord
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R32LocatedWord
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35NativeRootWord
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Every lifecycle occurrence before the Child3 extension is the
||| parent's genuine Begin, Iter, Iter, or Finish, strictly after root0.
export
0 siblingBAOldLifeSites : (slot : Nat) -> (action : Action Nat Bool (\key => Unit) Unit String) ->
  (0 actual : wordSlot slot (chainWord siblingPrefix ++
    [ORemove 2, ORemove 1, OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False)]) = Just action) ->
  (0 life : isLifecycleAction action = True) -> (actionOwner action = 0, LT 0 slot)
siblingBAOldLifeSites Z action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S Z) action actual life = case actual of Refl => (Refl, LTESucc LTEZero)
siblingBAOldLifeSites (S (S Z)) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S Z))) action actual life = case actual of Refl => (Refl, LTESucc LTEZero)
siblingBAOldLifeSites (S (S (S (S Z)))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S Z))))) action actual life = case actual of Refl => (Refl, LTESucc LTEZero)
siblingBAOldLifeSites (S (S (S (S (S (S Z)))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S Z))))))) action actual life = case actual of Refl => (Refl, LTESucc LTEZero)
siblingBAOldLifeSites (S (S (S (S (S (S (S (S Z)))))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S (S (S Z))))))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S (S (S (S Z)))))))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) action actual life = case actual of Refl => absurd life
siblingBAOldLifeSites (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))) action actual life = case actual of Refl impossible
