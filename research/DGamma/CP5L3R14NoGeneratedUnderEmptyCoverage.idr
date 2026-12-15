module DGamma.CP5L3R14NoGeneratedUnderEmptyCoverage

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R11CoveredOpening
import DGamma.CP5L3R11CoveredPrefix
import DGamma.CP5L3R11LicensedBirthOpening
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine licensing would put a real earlier parent Begin in the covered
||| lifecycle word. The empty order excludes that occurrence, hence the birth.
public export
0 l3r14NoGeneratedUnderEmptyCoverage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, finalState : SystemState name key value world error} -> {tape : Transitions initial finalState} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq tape ->
  LifecycleActorsCovered [] tape ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration child parent component tape -> Void
l3r14NoGeneratedUnderEmptyCoverage nameEq keyEq protocol replay covered birth =
  uninhabited (l3r11CoveredOpening (l3r11LicensedBirthOpening nameEq keyEq protocol replay birth)
    (l3r11CoveredPrefix (beforeRegistration birth)
      (MoreTransitions (registrationTransition birth) (afterRegistration birth))
      (replace {p = LifecycleActorsCovered []} (sym (registrationDecomposition birth)) covered)))
