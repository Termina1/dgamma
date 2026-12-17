module DGamma.R269ReadStrictRelease

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R264CoreCut
import DGamma.R266CrossedWidth
import DGamma.R266ReleaseOccurrence
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268BeforeMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268TerminalOwner
import DGamma.R269NativeReadWidth
import DGamma.R269OwnerBalance
import DGamma.R269PartitionRelease
import DGamma.R269ReleaseImage
import DGamma.R269ReleasePartition
import DGamma.R269ReleaseSourceBound
import DGamma.R269ReleaseTargetBound
import DGamma.R269Sweep

%default total
%unbound_implicits off

||| Resolve the actual independently mapped R266 release into the exact
||| surviving R268 native owner read, or exhibit the real pre-root residue
||| if the selected edge has already crossed. The source core is not used
||| as a substitute target segment in either branch.
public export
0 r269ReadStrictRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, bound : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component, payload : Component key value world error} -> {origin, at, width, opened : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> {core : Transitions start bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  transitionCount front + opened = S at -> (walk : R266ResidualPrefix old owner (coreResidue opening) width) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} -> {lo : Nat} ->
  R269Sweep lo (residualEndAt (r266ResidualEnd walk)) chain -> transitionCount front = S (S lo) ->
  {release : AttachedRelease name key world error value nameEq owner core payload} ->
  (observed : R266ReleaseOccurrence release chain (transitionCount front)) ->
  R269ReleasePartition (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
    (returnedRemove observed) (transitionCount front + locatedActionOrdinal (releaseOccurrence release))
r269ReadStrictRelease front {core} opening contact walk {lo} sweep sourceAt {release} observed =
  observe (r269ReleaseImage sweep observed
    (replace {p = \slot => LT lo (slot + locatedActionOrdinal (releaseOccurrence release))}
      (sym sourceAt) (lteSuccLeft (lteAddRight (S (S lo))))))
  where
    0 nativeEnd : transitionCount (appendTransitions front core) = S (residualEndAt (r266ResidualEnd walk)) +
      transitionCount (cutFront (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))))
    nativeEnd = trans (r269OwnerBalance front opening contact walk)
      (cong (S (residualEndAt (r266ResidualEnd walk)) +) (sym (r269NativeReadWidth
        (cutBack (originalOwnerSplit (r268CollectResidue walk))) (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))))

    0 observe : Either
      (S (locatedActionOrdinal (returnedRemove observed)) = transitionCount front + locatedActionOrdinal (releaseOccurrence release),
       LT (locatedActionOrdinal (returnedRemove observed)) (residualEndAt (r266ResidualEnd walk)))
      (locatedActionOrdinal (returnedRemove observed) = transitionCount front + locatedActionOrdinal (releaseOccurrence release),
       LT (residualEndAt (r266ResidualEnd walk)) (locatedActionOrdinal (returnedRemove observed))) ->
      R269ReleasePartition (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
        (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
        (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
        (returnedRemove observed) (transitionCount front + locatedActionOrdinal (releaseOccurrence release))
    observe placement = r269PartitionRelease (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))) (returnedRemove observed)
      (r269ReleaseTargetBound (lteAddRight (S (residualEndAt (r266ResidualEnd walk))))
        (replace {p = LT (transitionCount front + locatedActionOrdinal (releaseOccurrence release))} nativeEnd
          (r269ReleaseSourceBound front core (releaseOccurrence release))) placement) placement
