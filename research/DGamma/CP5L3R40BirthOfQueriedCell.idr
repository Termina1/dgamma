module DGamma.CP5L3R40BirthOfQueriedCell

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R27FinalCellFromLocatedBirth
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Recover the physical insertion of the queried current stamp and identify
||| its component and parent from the actual cell. The native suffix frame
||| excludes a root birth when the final cell has a literal ChildOf field.
public export
0 l3r40BirthOfQueriedCell :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, finish : SystemState name key value world error} -> {tape : Transitions initial finish} ->
  {last : Nat} -> {live : GenerationEnvironment name} ->
  GenerationTraceScan nameEq Z [] tape last live ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  (actor : name) -> (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} actor live = Just stamp ->
  (cell : Fiber name key value world error) -> lookupFiber @{nameEq} actor (registry finish) = Just cell ->
  (parent : name) -> fiberParent cell = ChildOf parent ->
  (birth : LocatedGeneratedRegistration actor parent (fiberComponent cell) tape ** stamp = registrationGeneration birth)
l3r40BirthOfQueriedCell {name} {key} {world} {error} {value} {nameEq} {tape} {last} {live}
    scanned aligned actor stamp current cell found parent owned =
  case currentBirthFromGenerationScan name key world error value nameEq tape last live scanned actor stamp current of
    origin => case l3r27FinalCellFromLocatedBirth scanned aligned (currentLocatedBirth origin)
      (cong generationBirthOrdinal (currentBirthStampExact origin)) current of
        (endCell ** (readback, componentExact, parentExact)) =>
          locate (currentBirthParent origin) (currentBirthComponent origin) (currentLocatedBirth origin)
            (currentBirthStampExact origin)
            (trans (sym parentExact) (trans (cong fiberParent (justInjective (trans (sym readback) found))) owned))
            (trans (sym componentExact) (cong fiberComponent (justInjective (trans (sym readback) found))))
  where
    0 locate : (atParent : Parent name) -> (atComponent : Component key value world error) ->
      (atBirth : LocatedActionOccurrence (OInsert actor atParent atComponent) tape) ->
      stamp = MkRegistrationGeneration actor (locatedActionOrdinal atBirth) ->
      atParent = ChildOf parent -> atComponent = fiberComponent cell ->
      (birth : LocatedGeneratedRegistration actor parent (fiberComponent cell) tape ** stamp = registrationGeneration birth)
    locate _ _ (MkLocatedActionOccurrence before born prior edge rest shape split) stamped Refl componentExact =
      replace {p = \component => (birth : LocatedGeneratedRegistration actor parent component tape ** stamp = registrationGeneration birth)}
        componentExact (MkLocatedGeneratedRegistration before born prior edge rest shape split ** stamped)
