module DGamma.CP5L3R11LicensedBirthOpening

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R5LocatedYield
import DGamma.CP5L3R7YieldInstalled
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Any disciplined generated birth, not just a classified discard, has a
||| real earlier parent opening from an empty origin. The birth's own prefix
||| is used, without consulting the scanner or an A9 packet.
public export
0 l3r11LicensedBirthOpening :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} ->
  (capital : ReplayInvariantBundle name key world error value protocol nameEq keyEq tape) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  LastOpeningResult name key world error value nameEq keyEq parent (beforeRegistration birth)
l3r11LicensedBirthOpening {name} {key} {world} {error} {value} nameEq keyEq protocol {initial} capital {parent} birth =
  extractLastOpening nameEq keyEq parent (beforeRegistration birth)
    (fst (alignedAppendSplit (beforeRegistration birth)
      (MoreTransitions (registrationTransition birth) (afterRegistration birth))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (registrationDecomposition birth)) (replayAligned capital))))
    (emptyRegistryUninstalled nameEq parent initial (replayInitialEmpty capital))
    (l3r7YieldInstalled (l3r5LocatedYield protocol nameEq birth (replayProvenance capital)))
