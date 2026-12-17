module DGamma.R274ReleaseInOriginalCore

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R264CoreCut
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R269LocalHit
import DGamma.R269OwnerBalance
import DGamma.R269ReadLocalHit
import DGamma.R269Sweep
import DGamma.R273PendingInterval
import DGamma.R274PendingReleaseOrigin

%default total
%unbound_implicits off

||| Use the admitted sweep and exact original core tally to localize
||| the proposed Remove's origin inside that original root-free core.
public export
0 r274ReleaseInOriginalCore : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, lo, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> (core : Transitions start end) -> (back : Transitions end sourceEnd) ->
  appendTransitions front (appendTransitions core back) = fromTape ->
  (opening : R264CoreCut nameEq owner core width) -> transitionCount front + width = S at ->
  (walk : R266ResidualPrefix old owner (coreResidue opening) (transitionCount (coreResidue opening))) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} ->
  R269Sweep lo (residualEndAt (r266ResidualEnd walk)) chain -> transitionCount front = S (S lo) ->
  (observed : R273PendingInterval nameEq keyEq owner root component lo (residualEndAt (r266ResidualEnd walk))
    (rootSite (terminalRoot (r266ResidualEnd walk)))) ->
  (release : AttachedRelease name key world error value nameEq owner (body observed) component) ->
  (hit : LocatedActionOccurrence (ORemove (releasedChild release)) (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))) **
    (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
     R269LocalHit front core (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)))
r274ReleaseInOriginalCore {lo} front core back split opening contact walk {chain} sweep startAt observed release =
  case r274PendingReleaseOrigin sweep observed release of
    (hit ** (state, lower, upper, original)) => (hit ** (state,
      r269ReadLocalHit front core back split (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit)
        (replace {p = \first => LTE first (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))}
          (sym startAt) (replace {p = LTE (S (S lo))} (sym original) (LTESucc lower)))
        (replace {p = LT (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit))}
          (trans (sym (r269OwnerBalance front opening contact walk)) (o19TransitionCountAppend front core))
          (replace {p = \slot => LT slot (S (residualEndAt (r266ResidualEnd walk)) +
              transitionCount (cutBack (originalOwnerSplit (r268CollectResidue walk))))} (sym original)
            (transitive (LTESucc upper) (lteAddRight (S (residualEndAt (r266ResidualEnd walk)))))))))
