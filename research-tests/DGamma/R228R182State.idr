module DGamma.R228R182State

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Original R182 independent states, including the original right-first 7..9 intermediates.
public export
restoredIndependentState : Nat -> SystemState Nat R45Key R45Value Unit String
restoredIndependentState Z = MkSystemState () emptyContext
restoredIndependentState (S Z) = MkSystemState ()
  (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl)
restoredIndependentState (S (S Z)) = MkSystemState ()
  (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
    (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl)
restoredIndependentState (S (S (S Z))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (freshFiber r45Child Root), Bind 0 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S Z)))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (freshFiber r45Child Root), Bind 0 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S Z))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)), Bind 0 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S Z)))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)), Bind 0 (MkFiber r45Child Root False emptyOwned (Active id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S (S Z))))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView)), Bind 0 (freshFiber r45Child Root)]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S (S (S Z)))))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)), Bind 0 (freshFiber r45Child Root)]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
restoredIndependentState (S (S (S (S (S (S (S (S (S later))))))))) = MkSystemState ()
  (MkCoeffectContext [Bind 1 (MkFiber r45Child Root False emptyOwned (Active id EmptyView)), Bind 0 (MkFiber r45Child Root False emptyOwned (Reloading [] id EmptyView))]
    (uniqueBindings (the (Registry Nat R45Key R45Value Unit String) (insertBinding @{r45NameEq} 1 (freshFiber r45Child Root)
      (insertBinding @{r45NameEq} 0 (freshFiber r45Child Root) emptyContext Refl) Refl))))
