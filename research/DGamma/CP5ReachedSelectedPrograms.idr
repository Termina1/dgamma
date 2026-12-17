module DGamma.CP5ReachedSelectedPrograms

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5L3R48OriginalUndo
import DGamma.CP5L3R48ReadOriginalUndo
import DGamma.CP5L3R52OriginalEndpointProvider
import DGamma.CP5L3R52ReachedPrecedenceRank
import DGamma.CP5L3R52ResolveSuccessfulEntries
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53OwnedProviderRead
import DGamma.CP5L3R53QuietActiveProvider
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5NativeCandidateIDs
import DGamma.CP5ReachedAmbient
import DGamma.CP5ReachedNativeSeed
import DGamma.CP5ReachedOriginalProgram
import DGamma.CP5ReachedOwnProgram
import DGamma.CP5ReachedSelectedAmbient
import DGamma.CP5ReachedSelectedSupport
import DGamma.CP5ReachedSelectedView
import DGamma.CP5TrivialAmbient
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Given common successful dependency values, the two real reached
||| activation spines calculate the same table and captured undo function.
export
0 reachedSelectionPairProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  TraceNoAmbientWrites left -> TraceNoAmbientWrites right ->
  {actor : name} -> {c : Component key value world error} -> {pL, pR : Parent name} -> {bL, bR : Bool} ->
  {tL, tR : OwnedTable key value (componentProvisions c)} ->
  {uL, uR : LocalState key value world (componentProvisions c) -> LocalState key value world (componentProvisions c)} ->
  {vL, vR : View name (dependencies (componentDependencies c))} ->
  L3R48OriginalUndo ne ke actor left c pL bL tL uL vL ->
  L3R48OriginalUndo ne ke actor right c pR bR tR uR vR ->
  ((wanted : key) -> (slot : Elem wanted (dependencies (componentDependencies c))) ->
    (provided : value wanted ** (providerValueAt @{ne} @{ke} (l3r52ViewProviderAt vL slot) wanted endL = Just provided,
      providerValueAt @{ne} @{ke} (l3r52ViewProviderAt vR slot) wanted endR = Just provided))) ->
  (ownedValues tL = ownedValues tR, uL = uR)
reachedSelectionPairProgram {ne} {ke} {endL} {endR} {left} {right} {ids} frame silentL silentR
    {c} {tL} {tR} {uL} {uR} {vL} {vR} a b providers =
  case l3r52ResolveSuccessfulEntries ne ke (dependencies (componentDependencies c)) endL endR vL vR providers of
    (shared ** (readL, readR)) =>
      case readOriginalProgram a (wordAligned (physicalWordL ids)) (selectionValid frame) silentL of
        (capL ** (capReadL, runL)) => case readOriginalProgram b (wordAligned (physicalWordR ids)) (selectionValid frame) silentR of
          (capR ** (capReadR, runR)) =>
            sameRun (justInjective (trans (sym capReadL) readL)) (justInjective (trans (sym capReadR) readR))
              (trans (reachedNativeSeedEmpty a (selectionEmpty frame) (wordAligned (physicalWordL ids)) silentL)
                (sym (reachedNativeSeedEmpty b (selectionEmpty frame) (wordAligned (physicalWordR ids)) silentR)))
              (trans (reachedSegmentAmbient left (\_, there => there) silentL)
                (sym (reachedSegmentAmbient right (\_, there => there) silentR))) runL runR
  where
    0 sameRun : {capL, capR, shared : DepValues key value (dependencies (componentDependencies c))} ->
      capL = shared -> capR = shared ->
      ownedValues (nativeSeedTable a) = ownedValues (nativeSeedTable b) -> worldState endL = worldState endR ->
      runQuietProgram ke c capL (worldState endL) (componentProgram c) (ownedValues (nativeSeedTable a)) id = Just (ownedValues tL, uL) ->
      runQuietProgram ke c capR (worldState endR) (componentProgram c) (ownedValues (nativeSeedTable b)) id = Just (ownedValues tR, uR) ->
      (ownedValues tL = ownedValues tR, uL = uR)
    sameRun Refl Refl seeds ambient runL runR =
      let 0 together = justInjective (trans (sym runL) (trans
            (cong2 (\w, seed => runQuietProgram ke c shared w (componentProgram c) seed id) ambient seeds)
            runR))
      in (cong fst together, cong snd together)
