module DGamma.CP5L3R6ScannerDiscardPrepend

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Preserve the authentic child site, parental activation, origin and
||| own close when one native step is prepended to the scanned segment.
export
0 l3r6ScannerDiscardPrepend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) ->
  {initial, finalState, start, middle, end : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (ordinal : Nat) ->
  (step : Transition start middle) -> (rest : Transitions middle end) ->
  (stamp : RegistrationGeneration name) ->
  L3R6ScannerDiscardOrigin name key world error value nameEq whole (S ordinal) rest stamp ->
  L3R6ScannerDiscardOrigin name key world error value nameEq whole ordinal (MoreTransitions step rest) stamp
l3r6ScannerDiscardPrepend nameEq whole ordinal step rest stamp
  (MkL3R6ScannerDiscardOrigin child parent component
    (MkLocatedActionOccurrence before afterState prior birth suffix actionExact decomposition)
    index activation exact observed closes parentBirth) =
  MkL3R6ScannerDiscardOrigin child parent component
    (MkLocatedActionOccurrence before afterState (MoreTransitions step prior) birth suffix actionExact
      (cong (MoreTransitions step) decomposition)) index activation
    (trans exact (cong (MkRegistrationGeneration child) (plusSuccRightSucc ordinal (transitionCount prior))))
    (replace {p = \at => eventParentActivation (registrationEventAt @{nameEq} at index child parent component) = Just activation}
      (plusSuccRightSucc ordinal (transitionCount prior)) observed)
    closes parentBirth
