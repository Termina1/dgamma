module DGamma.CP5L3R11CrossedAcceptedRootFixed

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedOriginalRootGuards
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Derive root fixation from the accepted input field at the real left
||| original lookup, not from an extra equation about a proposed map.
public export
0 l3r11CrossedAcceptedRootFixed : (sideL, sideR : Bool) ->
  (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  renameForward (currentNameBijection (endpointRenaming inputs)) 0 = 0
l3r11CrossedAcceptedRootFixed sideL sideR inputs = observed
  (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r7FixtureReach sideL)))) Refl
  (fst (l3r11CrossedOriginalRootGuards sideL))
  where
    0 observed : (row : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
      (0 found : lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 0 (registry (DPair.fst (l3r7FixtureReach sideL))) = row) ->
      map (\fiber => (fiberParent fiber, retired fiber, fiberComponent fiber)) row = Just (Root, True, l3r7FixtureComponent 0) ->
      renameForward (currentNameBijection (endpointRenaming inputs)) 0 = 0
    observed Nothing _ raw = case raw of Refl impossible
    observed (Just fiber) found raw = leftLiveRootFixed (endpointRenaming inputs) 0 fiber found
      (cong fst (justInjective raw))
