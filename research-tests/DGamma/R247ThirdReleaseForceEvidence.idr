module DGamma.R247ThirdReleaseForceEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.R236NativeTape
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R246ThirdRootPosition
import DGamma.R247LocatedBeforeValid
import DGamma.R247LocatedRootPhase
import DGamma.R247SharedReleaseBlocksInsertion
import DGamma.R247ThirdReachedReleaseSite
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Independently corroborate a reached-core release on the true third
||| tape. The shared provision blocks the distinct root at the checked
||| removal cut; the real later root is eligible at its own cut. This does
||| not claim the child was the only blocker or attach the intervening band.
public export
0 r247ThirdReleaseForceEvidence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor : name} -> (owner, root : name) -> (component : Component key value world error) ->
  {reached : Transitions initial reachedEnd} ->
  (segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached) ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  (release : AttachedRelease name key world error value nameEq owner (ownerBeforeLast (terminalBoundary node)) component) ->
  Not (root = releasedChild release) ->
  (control : LocatedActionOccurrence (ORemove (releasedChild release)) (swappedTrace (terminalResult node)) **
    birth : LocatedActionOccurrence (OInsert root Root component) (swappedTrace (terminalResult node)) **
    (LT (locatedActionOrdinal control) (locatedActionOrdinal birth),
     provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
        (bindings (registry (actionBeforeState control))) = False,
     provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error} (componentProvisions component)
        (bindings (registry (actionBeforeState birth))) = True))
r247ThirdReleaseForceEvidence {name} {key} {world} {error} {value} protocol nameEq keyEq {earlier} {core}
    owner root component segments node release distinct =
  case r247ThirdReachedReleaseSite node release of
    (hit ** (state, offset, _)) => case r246ThirdRootPosition segments node of
      (birth ** absolute) => (hit ** birth ** (physicalOrder hit birth offset absolute,
        replace {p = \at => provisionsDisjointFrom @{keyEq} {name} {key} {value} {world} {error}
          (componentProvisions component) (bindings (registry at)) = False} (sym state)
          (r247SharedReleaseBlocksInsertion nameEq keyEq root component release distinct
            (replace {p = \at => registryWellFormed @{nameEq} @{keyEq} {name} {key} {value} {world} {error} at = True} state
              (r247LocatedBeforeValid protocol nameEq keyEq (swappedPremises (terminalResult node)) hit))),
        fst (snd (r247LocatedRootPhase nameEq keyEq root component (replayAligned (swappedPremises (terminalResult node))) birth))))
  where
    0 liftStart : (start : Nat) -> {left, right : Nat} -> LT left right -> LT (start + left) (start + right)
    liftStart Z bound = bound
    liftStart (S k) bound = LTESucc (liftStart k bound)

    0 physicalOrder :
      (hit : LocatedActionOccurrence (ORemove (releasedChild release)) (swappedTrace (terminalResult node))) ->
      (birth : LocatedActionOccurrence (OInsert root Root component) (swappedTrace (terminalResult node))) ->
      locatedActionOrdinal hit = transitionCount earlier + locatedActionOrdinal (releaseOccurrence release) ->
      locatedActionOrdinal birth = S (S (transitionCount (appendTransitions earlier core))) ->
      LT (locatedActionOrdinal hit) (locatedActionOrdinal birth)
    physicalOrder hit birth offset absolute =
      replace {p = \both => LT (fst both) (snd both)} (sym (cong2 MkPair offset
        (trans absolute (trans (cong (\count => S (S count)) (sym (ownerNeighborCoordinate (terminalBoundary node))))
          (cong (\count => S (S (S count))) (r236NativeAppendCount earlier (ownerBeforeLast (terminalBoundary node))))))))
        (lteSuccRight (lteSuccRight (lteSuccRight (liftStart (transitionCount earlier) (o19LocatedOrdinalBound (releaseOccurrence release))))))
