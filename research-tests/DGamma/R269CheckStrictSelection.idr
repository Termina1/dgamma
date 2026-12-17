module DGamma.R269CheckStrictSelection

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

import DGamma.R264BundleReadback
import DGamma.R264FirstBundleRoot
import DGamma.R264LocatedHead
import DGamma.R264RegistrationRow
import DGamma.R266BundleReleaseFor
import DGamma.R266ReturnedRelease
import DGamma.R267BundleCells
import DGamma.R267MappedCell
import DGamma.R267OpenFirstBundle
import DGamma.R269CheckReleaseBirth
import DGamma.R269ReadStrictRelease
import DGamma.R269ReleaseBirthGuards
import DGamma.R269SelectedReleaseCheck

%default total
%unbound_implicits off

||| Couple the first actual R267 Insert with its selected R266 Remove,
||| rechecking the cut guards only on the exact R268 tape splits.
public export
0 r269CheckStrictSelection : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, sourceEnd, start, bound, end : SystemState name key value world error} ->
  {source : Transitions initial final} -> {fromTape : Transitions initial sourceEnd} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width, opened : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  (front : Transitions initial start) -> {core : Transitions start bound} -> (opening : R264CoreCut nameEq owner core opened) ->
  transitionCount front + opened = S at -> (walk : R266ResidualPrefix old owner (coreResidue opening) width) ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq fromTape
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))} -> {lo : Nat} ->
  R269Sweep lo (residualEndAt (r266ResidualEnd walk)) chain -> transitionCount front = S (S lo) ->
  {bundle : Transitions bound end} -> (firstRoot : R264FirstBundleRoot nameEq keyEq owner core bundle) ->
  (cells : R267BundleCells chain (appendTransitions front core) (r267OpenFirstBundle firstRoot)) ->
  (releaseRead : R266BundleReleaseFor firstRoot chain (transitionCount front)) ->
  R269SelectedReleaseCheck front firstRoot cells
    (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
    (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))) releaseRead
r269CheckStrictSelection front opening contact walk sweep sourceAt R264NoBundleRoot R267CellsEnd _ = ()
r269CheckStrictSelection front opening contact walk sweep sourceAt (R264FirstBundleRead _ _ _ release _ _) (R267CellsBirth head _)
    (observed ** returned) = finish (r269ReadStrictRelease front opening contact walk sweep sourceAt observed)
  where
    0 finish : (partition : R269ReleasePartition (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
        (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
        (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
        (returnedRemove observed) (transitionCount front + locatedActionOrdinal (releaseOccurrence release))) ->
      (located : R269ReleasePartition (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
        (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
        (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk)))
        (returnedRemove observed) (transitionCount front + locatedActionOrdinal (releaseOccurrence release)) **
        R269ReleaseBirthGuards observed (mappedHit head) located)
    finish partition = (partition ** r269CheckReleaseBirth returned
      (cursorBundle (rootCursor (terminalRoot (r266ResidualEnd walk))))
      (cursorUnique (rootCursor (terminalRoot (r266ResidualEnd walk)))) (mappedHit head)
      (r268BeforeMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (r268AfterMeasured (rootSite (terminalRoot (r266ResidualEnd walk))))
      (readSplit (r268ReadOwner (r266ResidualEnd walk) (r268CollectResidue walk))) partition)
