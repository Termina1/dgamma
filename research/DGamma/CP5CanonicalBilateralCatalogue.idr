module DGamma.CP5CanonicalBilateralCatalogue

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalCatalogRoster
import DGamma.CP5CanonicalCatalogueTagSet
import DGamma.CP5CanonicalCursor
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalReducedRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R9LocatedBirthDiscipline
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5O20GlobalActivationHistorySpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

private
0 presentReductionTag : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, final : SystemState name key value world error} -> {original : Transitions initial final} ->
  {index : RegistrationIndexState name} -> {events : List (RegistrationEvent name key world error value)} ->
  (scan : O20NativeActivationScan ne 0 emptyRegistrationIndex original index events) ->
  (reduction : ClosingFreeReduction name key world error value protocol ne ke original) ->
  (event : RegistrationEvent name key world error value) -> Elem event events -> CatalogEntry protocol (eventComponent event)
presentReductionTag {ne} {protocol} scan reduction event present =
  case retainedInputSurvivesReduction scan reduction event present of
    (birth ** _) => case l3r9LocatedBirthDiscipline protocol ne birth (replayDiscipline (chainReplayCapital (reducedPremises reduction))) of
      (yielded, _) => MkCatalogEntry (yieldTag yielded) (catalogYieldsComponent yielded)

||| The fixed finite tag domain includes the authentic original and
||| closing-free cuts on *both* sides, normalized as a set in the reference
||| component's type. Choosing the other existence tape must not narrow
||| this domain to a reference-only singleton.
export
0 bilateralReductionBirthEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : GuardInputRoster ne ke left right inputs) -> NativeEpisodeInputs protocol inputs ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  (event : RegistrationEvent name key world error value) -> Elem event (rightChronology (retainedBirthChronologies roster)) ->
  List (CatalogEntry protocol (eventComponent event))
bilateralReductionBirthEntries {protocol} roster cap left right event present =
  case o20ChronologyRightCovered (chronologyPairing (retainedBirthChronologies roster)) event present of
    (mirror ** (there, matched)) => canonicalEntries (canonicalCatalogue
      (matchedCatalogEntries cap roster event present ++
        [replace {p = CatalogEntry protocol} (matchedComponent matched)
          (presentReductionTag (leftChronologyScan (retainedBirthChronologies roster)) left mirror there),
         presentReductionTag (rightChronologyScan (retainedBirthChronologies roster)) right event present]))

export
0 bilateralReductionCatalogue : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} ->
  {inputs : SameOrchestrationModuloGenerated ne ke left right} ->
  (roster : CommonGuardRoster inputs) -> NativeEpisodeInputs protocol inputs ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  WordCatalogEntries protocol (map slotAction (commonGuardSlots ne roster))
bilateralReductionCatalogue ne roster cap left right = commonGuardCatalogFromBirths ne roster
  (bilateralReductionBirthEntries (orchestrationSlots roster) cap left right)
