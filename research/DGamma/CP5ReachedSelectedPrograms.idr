module DGamma.CP5ReachedSelectedPrograms

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution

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

||| Descend through the seed's authenticated provider/consumer edges. At
||| every lower rank the chosen provider is an actual Active row, obtained
||| by common physical IDs before reading either of its captured results.
export
0 reachedSelectionRankedProgram :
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
  (bound : Nat) -> {rank : Nat} -> registrationRank protocol c = Just rank -> LT rank bound ->
  (ownedValues tL = ownedValues tR, uL = uR)
reachedSelectionRankedProgram frame silentL silentR a b Z ranked smaller = case smaller of _ impossible
reachedSelectionRankedProgram {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {endL} {endR} {left} {right}
    {ids} frame silentL silentR {actor} {c} {pL} {bL} {tL} {uL} {vL} {vR} a b (S bound) ranked (LTESucc below) =
  reachedSelectionPairProgram frame silentL silentR a b providers
  where
    0 belowVia : {lower, current, ceiling : Nat} -> LTE lower current -> LTE current ceiling -> LTE lower ceiling
    belowVia LTEZero _ = LTEZero
    belowVia (LTESucc low) (LTESucc high) = LTESucc (belowVia low high)

    0 providers : (wanted : key) -> (slot : Elem wanted (dependencies (componentDependencies c))) ->
      (provided : value wanted ** (providerValueAt @{ne} @{ke} (l3r52ViewProviderAt vL slot) wanted endL = Just provided,
        providerValueAt @{ne} @{ke} (l3r52ViewProviderAt vR slot) wanted endR = Just provided))
    providers wanted slot = case l3r52OriginalEndpointProvider a (wordAligned (physicalWordL ids))
        (selectionValid frame) (seedSettled frame) wanted slot of
      (observed ** snapL ** (scanL, _, declares)) => case l3r52OriginalEndpointProvider b (wordAligned (physicalWordR ids))
          (selectionValid frame) (candidateSettled frame) wanted slot of
        (_ ** _ ** (scanR, _, _)) => case l3r53QuietActiveProvider snapL (seedSettled frame) of
          (providerC ** providerP ** providerB ** providerT ** providerU ** providerV ** (same, found, installed)) =>
            case l3r52ReachedPrecedenceRank ne ke protocol
                (MkReachedFromEmpty initial left (wordAligned (physicalWordL ids)) (selectionEmpty frame) (selectionValid frame))
                (seedDisciplined frame) {provider = l3r52ViewProviderAt vL slot} {consumer = actor}
                (MkPrecedenceEdge wanted (stableValueFiber snapL) (MkFiber c pL bL tL (Active uL vL))
                  (stableValueFound snapL) (originalUndoLookup a) declares slot) of
              (lower ** upper ** (providerRank, consumerRank, decrease)) =>
                (observed ** (stableValuePresent snapL, consume providerC providerP providerB providerT providerU providerV found installed
                  (trans (sym (cong (registrationRank protocol . fiberComponent) same)) providerRank)
                  (belowVia (replace {p = LT lower} (justInjective (trans (sym consumerRank) ranked)) decrease) below)
                  (justInjective (trans (sym scanR) (reachedSelectionProviderForward frame wanted _ scanL)))))
      where
        0 consume : (pc : Component key value world error) -> (pp : Parent name) -> (pb : Bool) ->
          (pt : OwnedTable key value (componentProvisions pc)) ->
          (pu : LocalState key value world (componentProvisions pc) -> LocalState key value world (componentProvisions pc)) ->
          (pv : View name (dependencies (componentDependencies pc))) ->
          lookupFiber @{ne} (l3r52ViewProviderAt vL slot) (registry endL) = Just (MkFiber pc pp pb pt (Active pu pv)) ->
          {provided : value wanted} -> lookupBinding @{ke} wanted (ownedValues pt) = Just provided ->
          {lower : Nat} -> registrationRank protocol pc = Just lower -> LT lower bound ->
          l3r52ViewProviderAt vR slot = l3r52ViewProviderAt vL slot ->
          providerValueAt @{ne} @{ke} (l3r52ViewProviderAt vR slot) wanted endR = Just provided
        consume pc pp pb pt pu pv found installed lowerRank smaller sameName =
          case reachedSelectionActiveForward frame (l3r52ViewProviderAt vL slot) (MkL3R65ActiveRow pc pp pb pt pu pv found) of
            (peer ** metadata) => atPeer peer (cong snd metadata)
          where
            0 atPeer : (peer : L3R65ActiveRow ne endR (l3r52ViewProviderAt vL slot)) -> pc = activeComponent peer ->
              providerValueAt @{ne} @{ke} (l3r52ViewProviderAt vR slot) wanted endR = Just provided
            atPeer (MkL3R65ActiveRow _ qp qb qt qu qv seen) Refl =
              trans (cong (\owner => providerValueAt @{ne} @{ke} owner wanted endR) sameName)
                (trans (l3r53OwnedProviderRead ne ke (l3r52ViewProviderAt vL slot) wanted endR
                  (MkFiber pc qp qb qt (Active qu qv)) seen)
                  (trans (sym (cong (lookupBinding @{ke} wanted) (fst (reachedSelectionRankedProgram frame silentL silentR
                    (l3r48ReadOriginalUndo ne ke (l3r52ViewProviderAt vL slot) left (wordAligned (physicalWordL ids))
                      (selectionEmpty frame) pc pp pb pt pu pv found)
                    (l3r48ReadOriginalUndo ne ke (l3r52ViewProviderAt vL slot) right (wordAligned (physicalWordR ids))
                      (selectionEmpty frame) pc qp qb qt qu qv seen)
                    bound lowerRank smaller)))) installed))

||| Read complete Active semantic fields from the two actual checked cuts;
||| the initial rank is computed from checked registration discipline.
export
0 reachedSelectionActiveResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  {ids : NativeCandidateIDs ne ke left right} -> ReachedSelectionFrame protocol ids ->
  TraceNoAmbientWrites left -> TraceNoAmbientWrites right ->
  (actor : name) -> (c : Component key value world error) -> (pL, pR : Parent name) -> (bL, bR : Bool) ->
  (tL, tR : OwnedTable key value (componentProvisions c)) ->
  (uL, uR : LocalState key value world (componentProvisions c) -> LocalState key value world (componentProvisions c)) ->
  (vL, vR : View name (dependencies (componentDependencies c))) ->
  lookupFiber @{ne} actor (registry endL) = Just (MkFiber c pL bL tL (Active uL vL)) ->
  lookupFiber @{ne} actor (registry endR) = Just (MkFiber c pR bR tR (Active uR vR)) ->
  (ownedValues tL = ownedValues tR, uL = uR, vL = vR)
reachedSelectionActiveResult {name} {key} {world} {error} {value} {ne} {ke} {protocol} {initial} {endL} {left} {right} {ids}
    frame silentL silentR actor c pL pR bL bR tL tR uL uR vL vR foundL foundR =
  case reachedRegistryProtocolRanked protocol ne ke
    (MkReachedFromEmpty initial left (wordAligned (physicalWordL ids)) (selectionEmpty frame) (selectionValid frame))
    (registrationDisciplineProvenance protocol ne left (seedDisciplined frame)) actor (MkFiber c pL bL tL (Active uL vL)) foundL of
    (r ** ranked) => case reachedSelectionRankedProgram frame silentL silentR a b (S r) ranked (LTESucc reflexive) of
      (rows, undo) => (rows, undo, reachedSelectionSameView frame vL vR readL readR)
  where
    0 a : L3R48OriginalUndo ne ke actor left c pL bL tL uL vL
    a = l3r48ReadOriginalUndo ne ke actor left (wordAligned (physicalWordL ids)) (selectionEmpty frame) c pL bL tL uL vL foundL
    0 b : L3R48OriginalUndo ne ke actor right c pR bR tR uR vR
    b = l3r48ReadOriginalUndo ne ke actor right (wordAligned (physicalWordR ids)) (selectionEmpty frame) c pR bR tR uR vR foundR

    0 readL : (wanted : key) -> (slot : Elem wanted (dependencies (componentDependencies c))) ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endL) = Just (l3r52ViewProviderAt vL slot)
    readL wanted slot = case l3r52OriginalEndpointProvider a (wordAligned (physicalWordL ids))
        (selectionValid frame) (seedSettled frame) wanted slot of
      (_ ** _ ** (read, _, _)) => read

    0 readR : (wanted : key) -> (slot : Elem wanted (dependencies (componentDependencies c))) ->
      providerOf @{ne} @{ke} {value} {world} {error} wanted (registry endR) = Just (l3r52ViewProviderAt vR slot)
    readR wanted slot = case l3r52OriginalEndpointProvider b (wordAligned (physicalWordR ids))
        (selectionValid frame) (candidateSettled frame) wanted slot of
      (_ ** _ ** (read, _, _)) => read
