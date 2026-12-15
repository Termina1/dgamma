module DGamma.L2R81NativeRetireRemoveQuiet

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R81CheckedKeylessRemove

%default total
%unbound_implicits off

||| Prefix the witnessed Retire/Remove pair. The second edge is quiet
||| only by its actual retired row; the Retire action itself is silent.
export
0 nativeRetireRemoveQuiet :
  {first, a, b, c, final : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions first a) -> (retire : Transition a b) -> (remove : Transition b c) ->
  {tail : Transitions c final} -> (seed : Component Bool (\_ => Unit) Unit String) ->
  (0 rLabel : transitionAction retire = ORetire 5) -> (0 dLabel : transitionAction remove = ORemove 5) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
    {value = \_ => Unit} 5 (registry b) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))) ->
  (0 rest : ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed
    (appendTransitions (appendTransitions past (MoreTransitions retire NoTransitions)) (MoreTransitions remove NoTransitions)) tail) ->
  ReleaseQuietCuts (fst fixtureDictionaries) (snd fixtureDictionaries) seed past (MoreTransitions retire (MoreTransitions remove tail))
nativeRetireRemoveQuiet {a} past retire remove seed rLabel dLabel found rest = NativeCutStep rejected
  (NativeCutStep (checkedKeylessRemove remove dLabel found seed) rest)
  where
    0 rejected : ownChildReleaseStep (fst fixtureDictionaries) (snd fixtureDictionaries) seed a (transitionAction retire) = False
    rejected = rewrite rLabel in Refl
