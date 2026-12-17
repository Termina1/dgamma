module DGamma.L2R108DeriveCutGuards

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R91ExactScreenPermission
import DGamma.L2R92PositiveScreenAtPhysicalCut
import DGamma.L2R93ProductionScreenFacts
import DGamma.L2R93FactsGiveProductionScreen
import DGamma.L2R95NativeCutValidity
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OriginalCells
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108LateRootGuards
import DGamma.L2R108RootChildExclusion
import DGamma.L2R108PacketRows
import DGamma.L2R108DerivePacketRows
import DGamma.L2R108ScreenFromRows
import DGamma.L2R108RootOwnerExclusion
import DGamma.L2R108BackwardPacketAbsence
import DGamma.L2R108PacketCutGuards

%default total
%unbound_implicits off

||| Derive production compatibility and native evaluator guards from the
||| exact original packet and supplied real late Root, not from its ordinal alone.
export
0 deriveCutGuards : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  (0 cells : OriginalCells owner child (cutSuffix cut)) -> (0 checked : OriginalCheckedCells owner child (cutSuffix cut)) ->
  PacketCutGuards (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
    owner child root moving cut prior
deriveCutGuards {name} {key} {world} {error} {value} {owner} {child} {root} {moving} birth {ordinal} cut prior
    {initialName} {initialKey} initialValid unique cells checked =
  MkPacketCutGuards screen positive notOwner notChild (backwardPacketAbsence (fst (nativeDecisions (locatedTransition birth)))
    checked notOwner notChild (fst late))
    (exactScreenPermission (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
      moving cut prior positive)
    (nativeCutValidity initialName (fst (nativeDecisions (locatedTransition birth))) initialKey
      (snd (nativeDecisions (locatedTransition birth))) cut initialValid)
  where
    0 late : (lookupFiber @{fst (nativeDecisions (locatedTransition birth))} {name} {key} {world} {error} {value}
      root (registry (actionBeforeState birth)) = Nothing,
      rootDeclaredProvisionsFree name key world error value (snd (nativeDecisions (locatedTransition birth))) moving (actionBeforeState birth) = True)
    late = lateRootGuards root moving (locatedTransition birth) (locatedAction birth)

    0 rows : PacketRows (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
      moving owner child (cutSuffix cut)
    rows = derivePacketRows (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth))) moving checked (snd late)

    0 notOwner : Not (root = owner)
    notOwner = rootOwnerExclusion rows (fst late)

    0 notChild : Not (root = child)
    notChild = rootChildExclusion birth cut checked unique

    0 screen : ProductionScreenFacts (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth))) moving (cutSuffix cut)
    screen = screenFromRows (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth))) moving cells rows

    0 positive : DGamma.CP3.rootCutCompatible name key world error value (fst (nativeDecisions (locatedTransition birth)))
      (snd (nativeDecisions (locatedTransition birth))) moving ordinal prior = True
    positive = positiveScreenAtPhysicalCut (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
      moving cut prior (factsGiveProductionScreen (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth))) moving screen)
