module DGamma.R259R240SecondCount

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R230SerialRootBegin
import DGamma.R239SourceTail
import DGamma.R239ReturnedTail
import DGamma.R240OriginalRootBegin
import DGamma.R240SealedHead
import DGamma.R240RootFinishChain
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Only for the original family with no arbitrary continuation: both
||| actual node seals preserve the whole count of the three marked cells.
public export
0 r259R240SecondCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (owner, actor, root : name) -> (component : Component key value world error) ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq (r240OriginalWithTail input NoTransitions)) ->
  (empty : componentProgram (crossingReader (r239OriginalBeginView nameEq keyEq owner actor root component input)) = []) ->
  transitionCount (swappedTrace (finishResult (DPair.snd
    (r240SecondSwap protocol nameEq keyEq owner actor root component input NoTransitions bundle empty)))) =
  S (S (S (transitionCount (r239Front input))))
r259R240SecondCount protocol nameEq keyEq owner actor root component input bundle empty =
  trans (o19FiniteTraceCount (r240TwoFinite protocol nameEq keyEq owner actor root component input NoTransitions bundle empty))
    (trans (cong transitionCount (sym (originalDecomposition
      (r240FirstSwap protocol nameEq keyEq owner actor root component input NoTransitions bundle))))
      (trans (o19TransitionCountAppend (r239Front input) (MoreTransitions (r240SourceRoot input)
        (MoreTransitions (beginTransition (sourceOpening input)) (r240SourceSuffix input NoTransitions))))
        (threeAtEnd (transitionCount (r239Front input)))))
  where
    0 threeAtEnd : (n : Nat) -> n + 3 = S (S (S n))
    threeAtEnd Z = Refl
    threeAtEnd (S n) = cong S (threeAtEnd n)
