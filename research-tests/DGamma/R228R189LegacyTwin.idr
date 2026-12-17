module DGamma.R228R189LegacyTwin

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19OperationalAssemblySpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R224LegacySyntax
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R228R182State
import DGamma.R228R182Capital
import DGamma.R228R182Blocks
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The original source root occurrence classifier for the real six-edge trace.
public export
0 restoredBirthPosition : (selected, ordinal : Nat) ->
  (rawInsertionNameAt Nat R45Key Unit String R45Value ordinal (restoredIndependentTrace False) =
    Just selected) -> (ordinal = selected)
restoredBirthPosition selected Z observed = justInjective observed
restoredBirthPosition selected (S Z) observed = justInjective observed
restoredBirthPosition selected (S (S Z)) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S Z))) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S (S Z)))) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S (S (S Z))))) observed = case observed of Refl impossible
restoredBirthPosition selected (S (S (S (S (S (S later)))))) observed =
  case observed of Refl impossible

||| The original raw-name uniqueness, determined at authentic insertion positions.
public export
0 restoredIndependentUnique : UniqueRawNameInsertions Nat R45Key Unit String R45Value
  r45NameEq r45KeyEq (restoredIndependentTrace False)
restoredIndependentUnique = MkUniqueRawNameInsertions
  (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (restoredBirthPosition selected (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
        selected leftParent leftComponent left))
      (sym (restoredBirthPosition selected (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
          selected rightParent rightComponent right))))

||| Generate the missing legacy argument on the exact two original bodies.
||| The concrete membership branches only select their actual native spines.
public export
0 restoredLegacyBodies : (actor : Nat) -> (member : Elem actor [0, 1]) ->
  LegacyActorOnly actor (blockBody (decomposedBlock restoredIndependentDecomposition actor member))
restoredLegacyBodies Z member =
  legacyBodyFromSyntax (blockActorOnly (restoredIndependentBlocks Z member)) Refl
restoredLegacyBodies (S Z) member =
  legacyBodyFromSyntax (blockActorOnly (restoredIndependentBlocks (S Z) member)) Refl
restoredLegacyBodies (S (S later)) member = case member of
  Here impossible
  There Here impossible
  There (There absent) => case absent of Here impossible; There rest impossible

||| Supported legacy public-call twin, in the historical unique/safety order.
||| The caller proves only recognition of original syntax; the new legacy
||| argument is produced here. The original unrestricted binding stays frozen.
export
0 restoredLegacyPublicTwin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  ((selected : name) -> (member : Elem selected sourceOrder) ->
    legacyBodySyntax (blockActorOnly (decomposedBlock blocks selected member)) = True) ->
  OperationalAdjacentBlockSwap name key world error value protocol nameEq keyEq swap source blocks premises safety
restoredLegacyPublicTwin nameEq keyEq protocol swap source blocks premises unique safety recognized =
  o19ActualOperationalBlockSwap nameEq keyEq protocol swap source blocks premises safety unique
    (\selected, member => legacyBodyFromSyntax (blockActorOnly (decomposedBlock blocks selected member))
      (recognized selected member))

||| Current direct assembler call on the historical R189 input. The final
||| argument is constructed by inspecting the two actual source body spines.
export
0 restoredR189Direct :
  OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    restoredSwapZeroOne (restoredIndependentTrace False) restoredIndependentDecomposition
    restoredIndependentBundle restoredIndependentSafety
restoredR189Direct = o19ActualOperationalBlockSwap r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
  (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle
  restoredIndependentSafety restoredIndependentUnique restoredLegacyBodies

||| Exercise the supported public-call arm at the very same historical input.
export
0 restoredR189Supported :
  OperationalAdjacentBlockSwap Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq
    restoredSwapZeroOne (restoredIndependentTrace False) restoredIndependentDecomposition
    restoredIndependentBundle restoredIndependentSafety
restoredR189Supported = restoredLegacyPublicTwin r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
  (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle
  restoredIndependentUnique restoredIndependentSafety recognized
  where
    0 recognized : (actor : Nat) -> (member : Elem actor [0, 1]) ->
      legacyBodySyntax (blockActorOnly (decomposedBlock restoredIndependentDecomposition actor member)) = True
    recognized Z member = Refl
    recognized (S Z) member = Refl
    recognized (S (S later)) member = case member of
      Here impossible
      There Here impossible
      There (There absent) => case absent of Here impossible; There rest impossible

||| Read the actual legacy public twin output: both selected reached blocks
||| and the physical original generation for any authentic reached root birth.
||| No equality between the two call results or minted target stamp is used.
export
0 restoredR189Readback :
  (LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 1 (blockSwapTrace restoredR189Supported),
   LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 0 (blockSwapTrace restoredR189Supported),
   (root : Nat) -> (component : Component R45Key R45Value Unit String) ->
   (birth : LocatedActionOccurrence (OInsert root Root component) (blockSwapTrace restoredR189Supported)) ->
   (origin : LocatedActionOccurrence (OInsert root Root component) (restoredIndependentTrace False) **
     (locatedRegistrationGeneration origin = MkRegistrationGeneration root root,
      transitionTag (locatedTransition origin) = transitionTag (locatedTransition birth))))
restoredR189Readback =
  (decomposedBlock (blockSwapBlocks restoredR189Supported) 1 Here,
   decomposedBlock (blockSwapBlocks restoredR189Supported) 0 (There Here),
   \root, component, birth => observe root component birth
     (replayActionOrigin (blockSwapOccurrenceCorrespondence restoredR189Supported) birth)
     (replayActionTagPreserved (blockSwapOccurrenceCorrespondence restoredR189Supported) birth))
  where
    0 observe : (root : Nat) -> (component : Component R45Key R45Value Unit String) ->
      (birth : LocatedActionOccurrence (OInsert root Root component) (blockSwapTrace restoredR189Supported)) ->
      (origin : LocatedActionOccurrence (OInsert root Root component) (restoredIndependentTrace False)) ->
      transitionTag (locatedTransition origin) = transitionTag (locatedTransition birth) ->
      (origin : LocatedActionOccurrence (OInsert root Root component) (restoredIndependentTrace False) **
        (locatedRegistrationGeneration origin = MkRegistrationGeneration root root,
         transitionTag (locatedTransition origin) = transitionTag (locatedTransition birth)))
    observe root component birth origin sameTag = (origin **
      (cong (MkRegistrationGeneration root) (restoredBirthPosition root (locatedActionOrdinal origin)
        (rawInsertionNameAtLocated Nat R45Key Unit String R45Value (restoredIndependentTrace False)
          root Root component origin)), sameTag))
