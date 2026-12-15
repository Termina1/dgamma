module DGamma.R266NativeAdvance

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| Orientation-neutral evidence for one native crossing of the actual
||| head. Both the exact suffix seal and the cursor's returned tape are kept.
public export
record R266NativeAdvance
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position : Nat}
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position)
  {request : Action name key value world error}
  (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request) where
  constructor MkR266NativeAdvance
  nativeDiamond : LocalRelationalDiamond name key world error value nameEq keyEq
    (locatedTransition (actualOccurrence (rootSite old))) (suffixHead head)
  nativeSeal : AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace (rootCursor old))
    (beforeActionOccurrence (actualOccurrence (rootSite old))) (locatedTransition (actualOccurrence (rootSite old)))
    (suffixHead head) (suffixRest head) nativeDiamond
  returnedRoot : R258RootCursor name key world error value protocol nameEq keyEq source root component origin (S position)
  0 returnedNative : the (end : SystemState name key value world error ** Transitions initial end)
    (cursorFinal (rootCursor returnedRoot) ** cursorTrace (rootCursor returnedRoot)) =
      (replayedFinal nativeSeal ** swappedTrace nativeSeal)
  0 oneExtension : NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
    (cursorTrace (rootCursor old)) (cursorTrace (rootCursor returnedRoot))
