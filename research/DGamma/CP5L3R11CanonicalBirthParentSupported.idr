module DGamma.CP5L3R11CanonicalBirthParentSupported

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R11CoveredOpening
import DGamma.CP5L3R11CoveredPrefix
import DGamma.CP5L3R11LicensedBirthOpening
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A canonical generated birth's actual parent was supported at the original
||| endpoint. Its native licensing supplies an earlier Begin; the schedule's
||| own coverage and support linearization supply the conclusion.
public export
0 l3r11CanonicalBirthParentSupported :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  {original : Transitions initial finalState} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component (canonicalTrace (canonicalSchedule capital))) ->
  isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent finalState = True
l3r11CanonicalBirthParentSupported nameEq keyEq protocol capital {parent} birth =
  orderSound (supportLinearization (canonicalSchedule capital)) parent
    (l3r11CoveredOpening (l3r11LicensedBirthOpening nameEq keyEq protocol (canonicalReplayPremises capital) birth)
      (l3r11CoveredPrefix (beforeRegistration birth)
        (MoreTransitions (registrationTransition birth) (afterRegistration birth))
        (replace {p = LifecycleActorsCovered (supportOrder (canonicalSchedule capital))}
          (sym (registrationDecomposition birth)) (lifecycleCoverage (canonicalSchedule capital)))))
