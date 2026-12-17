module DGamma.R221BirthTransport

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the given source occurrence's coordinate, not an independently chosen
||| target birth. The checked R220 producer is consumed at that coordinate.
export
0 r221ForwardOccurrence : {action : Action Nat ToyKey ToyValue ToyRuntime String} ->
  (source : LocatedActionOccurrence action (licensedTrace r213PairPlan)) ->
  (target : LocatedActionOccurrence (r220RenameAction action) (licensedTrace (snd r220BAPlan)) **
    (locatedActionOrdinal target = renameForward r220PositionSwap (locatedActionOrdinal source),
     transitionTag (locatedTransition target) = transitionTag (locatedTransition source)))
r221ForwardOccurrence source =
  r221TransportForward {size = 18} (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
    r220RenameAction r220PositionSwap Refl
    (r221ForwardFromInverse (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
      r220RenameAction r220PositionSwap image r220TargetOrigin) source
  where
    0 under : {width : Nat} -> (index : Fin width) -> LT (finToNat index) width
    under FZ = LTESucc LTEZero
    under (FS index) = LTESucc (under index)

    0 fixed : (point : Nat) -> LT point 2 -> renameForward r220PositionSwap point = point
    fixed Z _ = Refl
    fixed (S Z) _ = Refl
    fixed (S (S _)) (LTESucc (LTESucc LTEZero)) impossible

    0 image : (slot : Fin 18) -> (moved : Fin 18 **
      finToNat moved = renameForward r220PositionSwap (finToNat slot))
    image slot = case r221SwapBands slot of
      (moved ** Left (unchanged, early)) =>
        (moved ** trans unchanged (sym (fixed (finToNat slot) early)))
      (moved ** Right (offset ** Left (originalAt, movedAt))) =>
        (moved ** trans movedAt
          (trans (sym (fst (fst r220PositionLaw (finToNat offset) (under offset))))
            (sym (cong (renameForward r220PositionSwap) originalAt))))
      (moved ** Right (offset ** Right (originalAt, movedAt))) =>
        (moved ** trans movedAt
          (trans (sym (snd (fst r220PositionLaw (finToNat offset) (under offset))))
            (sym (cong (renameForward r220PositionSwap) originalAt))))

||| The inverse slot is selected from the supplied BA occurrence. Its origin
||| comes from the same existing pair, with the original component unchanged.
export
0 r221BackwardOccurrence : {action : Action Nat ToyKey ToyValue ToyRuntime String} ->
  (target : LocatedActionOccurrence action (licensedTrace (snd r220BAPlan))) ->
  (source : LocatedActionOccurrence (r220RenameAction action) (licensedTrace r213PairPlan) **
    (locatedActionOrdinal source = renameBackward r220PositionSwap (locatedActionOrdinal target),
     transitionTag (locatedTransition source) = transitionTag (locatedTransition target)))
r221BackwardOccurrence target =
  r221TransportBackward {size = 18} (licensedTrace r213PairPlan) (licensedTrace (snd r220BAPlan))
    r220RenameAction r220PositionSwap Refl r220TargetOrigin target
