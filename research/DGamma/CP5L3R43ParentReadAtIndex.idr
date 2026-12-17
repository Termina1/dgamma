module DGamma.CP5L3R43ParentReadAtIndex

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22IndexPrefix
import DGamma.CP5L3R27SplitGenerationScan
import DGamma.CP5L3R43BirthScanIndex
import DGamma.CP5L3R43ParentAtBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Take the scan on the literal prefix by splitting the actual whole
||| scan, then authenticate its observed parent at the classified cut.
public export
0 l3r43ParentReadAtIndex :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {tape : Transitions initial finalState} -> {rest : Transitions current finalState} ->
  {child, parent : name} -> {component : Component key value world error} ->
  {last : Nat} -> {finalLive : GenerationEnvironment name} -> {index : RegistrationIndexState name} ->
  (birth : LocatedGeneratedRegistration child parent component tape) ->
  GenerationTraceScan nameEq Z [] tape last finalLive ->
  L3R22IndexPrefix nameEq tape rest (registrationOrdinal birth) index ->
  (stamp : RegistrationGeneration name) ->
  lookupCurrentGeneration @{nameEq} parent (indexedLiveGenerations index) = Just stamp ->
  (readback : L3R43ParentAtBirth nameEq birth ** parentBirthStamp readback = stamp)
l3r43ParentReadAtIndex {nameEq} {parent} {last} {finalLive} birth full classified stamp found =
  case l3r27SplitGenerationScan (beforeRegistration birth)
    (MoreTransitions (registrationTransition birth) (afterRegistration birth))
    (replace {p = \word => GenerationTraceScan nameEq Z [] word last finalLive}
      (sym (registrationDecomposition birth)) full) of
    (ordinal ** live ** (_, exact, _)) => (MkL3R43ParentAtBirth ordinal live exact stamp
      (trans (cong (lookupCurrentGeneration @{nameEq} parent) (l3r43BirthScanIndex birth exact classified)) found) ** Refl)
