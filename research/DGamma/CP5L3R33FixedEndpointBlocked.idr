module DGamma.CP5L3R33FixedEndpointBlocked

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RejectEndpoint
import DGamma.CP5L3R33EndReadback
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The actual endpoint mismatch is independent of the supplied CP3 result
||| tree and its history map. The coordinate is exactly child 2 on both legs.
public export
0 l3r33FixedEndpointBlocked : {history : RegistrationGenerationBijection Nat} ->
  (tree : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) history
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)) ->
  Not (SystemEquivalentByRenamingModuloVestigial Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) tree identityNameBijection)
l3r33FixedEndpointBlocked {history} tree result = case l3r33EndReadback of
  (_, _, _, _, _, _, _, _, readL, readR, _, _) => l3r33RejectEndpoint
    {leftFirst = MkSystemState () emptyContext} {rightFirst = MkSystemState () emptyContext}
    {leftEnd = DPair.fst (l3r21RetainedReach True)} {rightEnd = afterRetire l3r33ActualFork}
    {left = DPair.fst (DPair.snd (l3r21RetainedReach True))} {right = rightTape l3r33ActualFork}
    {history} {tree} 2
    (readBit (\row => isActive (fiberLifecycle row)) _ False readL)
    (readBit (\row => isInactive (fiberLifecycle row)) _ True readR) result
  where
    0 readBit : (phase : Fiber Nat Void (const Unit) Unit Void -> Bool) ->
      (observed : Maybe (Fiber Nat Void (const Unit) Unit Void)) -> (bit : Bool) ->
      map (\row => (fiberParent row, retired row, phase row)) observed = Just (ChildOf 0, bit, True) ->
      map retired observed = Just bit
    readBit _ Nothing _ Refl impossible
    readBit _ (Just _) _ eq = cong (map (fst . snd)) eq
