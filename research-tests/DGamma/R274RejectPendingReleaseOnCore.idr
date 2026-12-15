module DGamma.R274RejectPendingReleaseOnCore

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R246ControlBirthReadback
import DGamma.R247LocatedBeforeValid
import DGamma.R258RootCursor
import DGamma.R264CoreCut
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R269AlignedSegment
import DGamma.R269LocalHit
import DGamma.R269Sweep
import DGamma.R273PendingInterval
import DGamma.R274CoreRootAtMember
import DGamma.R274DistinctRootChildKey
import DGamma.R274ReadReleaseBack
import DGamma.R274ReleaseInOriginalCore

%default total
%unbound_implicits off

||| Any putative release in the enlarged grammar's core would give two
||| resident source rows with a shared provision at its backmapped Remove.
public export
0 r274RejectPendingReleaseOnCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, lo, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> (core : Transitions start end) -> (back : Transitions end sourceEnd) ->
  appendTransitions front (appendTransitions core back) = fromTape -> ActorLifecycleCore nameEq owner core ->
  (before : ReplayInvariantBundle name key world error value protocol nameEq keyEq fromTape) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq fromTape ->
  lookupFiber @{nameEq} root (registry start) = Just (freshFiber component Root) -> Not (root = owner) ->
  (opening : R264CoreCut nameEq owner core width) -> transitionCount front + width = S at ->
  (walk : R266ResidualPrefix old owner (coreResidue opening) (transitionCount (coreResidue opening))) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} ->
  R269Sweep lo (residualEndAt (r266ResidualEnd walk)) chain -> transitionCount front = S (S lo) ->
  (observed : R273PendingInterval nameEq keyEq owner root component lo (residualEndAt (r266ResidualEnd walk))
    (rootSite (terminalRoot (r266ResidualEnd walk)))) ->
  Not (AttachedRelease name key world error value nameEq owner (body observed) component)
r274RejectPendingReleaseOnCore {protocol} {nameEq} {keyEq} {root} {owner} {component}
    front core back split grammar before unique present distinct opening contact walk {chain} sweep startAt observed release =
  case r274ReleaseInOriginalCore front core back split opening contact walk sweep startAt observed release of
    (hit ** (state, local)) => case r274ReadReleaseBack chain before (cursorBundle (rootCursor (terminalRoot (r266ResidualEnd walk))))
        unique release hit state of
      (rows ** (childOf, childKey)) => r274DistinctRootChildKey nameEq keyEq
        (actionBeforeState (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
        (r247LocatedBeforeValid protocol nameEq keyEq before (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))
        root (releasedChild release) owner component (controlOldRow rows)
        (replace {p = \state => lookupFiber @{nameEq} root (registry state) = Just (freshFiber component Root)} (sym (localBefore local))
          (r274CoreRootAtMember (r269AlignedSegment front core back split (replayAligned before)) grammar distinct
            (freshFiber component Root) Refl present (o19LocatedMember (localHit local))))
        (controlOldFound rows) childOf (sharedProvision release) (rootDeclares release) childKey
