module DGamma.R266ShiftCoreSites

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R266CoreSites
import DGamma.R266NativeAdvance
import DGamma.R266NodeSuffixTarget
import DGamma.R266OccursOffset
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Drop the source head only after a real crossing. Every surviving slot
||| is re-read using that single node on the precise returned cursor.
public export
0 r266ShiftCoreSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, middle, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {edge : Transition start middle} -> {rest : Transitions middle bound} ->
  R266CoreSites (MoreTransitions edge rest) (cursorTrace (rootCursor old)) (S position) ->
  {head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) (transitionAction edge)} ->
  (advance : R266NativeAdvance old head) ->
  R266CoreSites rest (cursorTrace (rootCursor (returnedRoot advance))) (S (S position))
r266ShiftCoreSites {name} {key} {world} {error} {value} {position} old {rest} sites advance = MkR266CoreSites read
  where
    0 read : {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
      (occ : OccursIn edge rest) -> R239MeasuredSite (transitionAction edge) (transitionTag edge)
        (S (S position) + r266OccursOffset occ) (cursorTrace (rootCursor (returnedRoot advance)))
    read {edge} occ = replace {p = \cap => R239MeasuredSite (transitionAction edge) (transitionTag edge)
        (S (S position) + r266OccursOffset occ) (DPair.snd cap)} (sym (returnedNative advance))
      (r266NodeSuffixTarget (nativeSeal advance)
        (replace {p = \at => LTE (S (S at)) (S (S position) + r266OccursOffset occ)}
          (sym (actualOrdinal (rootSite old))) (lteAddRight (S (S position))))
        (replace {p = \at => R239MeasuredSite (transitionAction edge) (transitionTag edge) at (cursorTrace (rootCursor old))}
          (sym (plusSuccRightSucc (S position) (r266OccursOffset occ))) (readCoreSite sites (OccursLater occ))))
