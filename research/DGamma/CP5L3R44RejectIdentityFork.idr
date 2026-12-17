module DGamma.CP5L3R44RejectIdentityFork

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33EndReadback
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R35ForkRawImages
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R43RetireAtStamp
import DGamma.CP5L3R44ForkRetire
import DGamma.CP5L3R44NoCheckedRetire
import DGamma.CP5L3R44R21WordNoRetire
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual ordinary left 2@5 query would transport the right 2@5
||| Retire back to the original left tape, whose word contains none.
public export
0 l3r44RejectIdentityFork : Not (L3R43PortableStaticDemand (DPair.fst l3r33SameInputs))
l3r44RejectIdentityFork demand = case l3r33EndReadback of
  (_, _, _, _, _, _, _, _, row, _, _, _) => observe _ Refl row
  where
    DecNat : DecEq Nat
    DecNat = %search

    Row : Type
    Row = Fiber Nat Void (const Unit) Unit Void

    0 clash : True = False -> Void
    clash Refl impossible

    0 refute : (image : Nat) -> 2 = image ->
      L3R43PortableStaticCriterion (DPair.fst l3r33SameInputs) 2 image -> Void
    refute image fixed criterion = l3r44NoCheckedRetire
      (DPair.snd (DPair.snd (l3r21RetainedReach True))) (l3r44R21WordNoRetire True)
      (nativeRetireBackward criterion (replace {p = \observed =>
        L3R43RetireAtStamp DecNat (rightTape l3r33ActualFork) observed}
        (justInjective (trans (sym live) (nativeCurrentR criterion))) l3r44ForkRetire))
      where
        0 live : lookupCurrentGeneration @{DecNat} image
          (rightFinalGenerations (generatedRegistrationTree (DPair.fst l3r33SameInputs))) = Just (MkRegistrationGeneration 2 5)
        live = trans (cong (\actor => lookupCurrentGeneration @{DecNat} actor
          (rightFinalGenerations (generatedRegistrationTree (DPair.fst l3r33SameInputs)))) (sym fixed))
          (trans (cong (lookupCurrentGeneration @{DecNat} 2) (snd (snd (snd (DPair.snd l3r33SameInputs))))) Refl)

    0 observe : (seen : Maybe Row) ->
      lookupFiber @{DecNat} 2 (registry (DPair.fst (l3r21RetainedReach True))) = seen ->
      map (\row => (fiberParent row, retired row, isActive (fiberLifecycle row))) seen = Just (ChildOf 0, False, True) -> Void
    observe Nothing _ Refl impossible
    observe (Just cell) found row = refute _ (fst l3r35ForkRawImages)
      (portableFromLeft demand 2 (MkRegistrationGeneration 2 5)
        (trans (cong (lookupCurrentGeneration @{DecNat} 2) (fst (snd (snd (DPair.snd l3r33SameInputs))))) Refl)
        cell found 0 (cong fst (justInjective row)) (\vestigial => clash
          (trans (sym (vestigialRetired vestigial))
            (trans (cong retired (justInjective (trans (sym (vestigialFiberPresent vestigial)) found)))
              (cong (fst . snd) (justInjective row))))))
