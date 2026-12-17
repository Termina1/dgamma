module DGamma.L2R91CheckedTargetInFixture

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R91AcceptedChainsAtTarget
import DGamma.L2R91FixedParentsDecision
import DGamma.L2R91FixedPairwiseDecision
import DGamma.L2R91FixedViewsDecision

%default total
%unbound_implicits off

||| Use the REAL last transition's target admission, under its own
||| dictionaries. Recheck its exact target's four finite observations under
||| the fixture decisions; do not identify dictionaries or registries.
export
0 checkedTargetInFixture :
  {before, target : SystemState Nat Bool (\_ => Unit) Unit String} -> (step : Transition before target) ->
  registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} target = True
checkedTargetInFixture {before} {target} (Fired ne ke action tag ran) =
  transport (checkedTransitionTargetValid (Fired {before} {afterState = target} ne ke action tag ran))
  where
    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    Rows : Type
    Rows = List (Binding Nat (FiberAt Nat Bool (\_ => Unit) Unit String))

    0 split : (a, b : Bool) -> (0 both : (a && b) = True) -> (a = True, b = True)
    split True _ both = (Refl, both)
    split False _ both = void (absurd both)

    parents : DecEq Nat -> Cells -> Rows -> Bool
    parents names cells rows = parentsInvariant @{names} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} rows cells

    chains : DecEq Nat -> Cells -> Rows -> Bool
    chains names cells rows = chainsInvariant @{names} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} (S (length rows)) rows cells

    provisions : DecEq Bool -> Rows -> Bool
    provisions keys rows = pairwiseProvisionInvariant @{keys} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} rows

    views : DecEq Nat -> DecEq Bool -> Cells -> Rows -> Bool
    views names keys cells rows = viewsInvariant @{names} @{keys} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} rows cells

    0 transport : (0 accepted : registryWellFormed @{ne} @{ke} target = True) ->
      registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} target = True
    transport oldValid =
      case split (parents ne (registry target) (registryFibers (registry target)))
          (chains ne (registry target) (registryFibers (registry target)) &&
           provisions ke (registryFibers (registry target)) && views ne ke (registry target) (registryFibers (registry target))) oldValid of
        (parentOK, tailOK) =>
          case split (chains ne (registry target) (registryFibers (registry target)))
              (provisions ke (registryFibers (registry target)) && views ne ke (registry target) (registryFibers (registry target))) tailOK of
            (chainOK, tailTwoOK) =>
              case split (provisions ke (registryFibers (registry target)))
                  (views ne ke (registry target) (registryFibers (registry target))) tailTwoOK of
                (provisionOK, viewOK) => cong2 (\a, b => a && b)
                  (trans (sym (fixedParentsDecision ne (fst fixtureDictionaries) (registryFibers (registry target)) (registry target))) parentOK)
                  (cong2 (\a, b => a && b)
                    (acceptedChainsAtTarget ne (fst fixtureDictionaries) (S (length (registryFibers (registry target))))
                      (registryFibers (registry target)) (registry target) chainOK)
                    (cong2 (\a, b => a && b)
                      (trans (sym (fixedPairwiseDecision ke (snd fixtureDictionaries) (registryFibers (registry target)))) provisionOK)
                      (trans (sym (fixedViewsDecision ne (fst fixtureDictionaries) ke (snd fixtureDictionaries)
                        (registryFibers (registry target)) (registry target))) viewOK)))
