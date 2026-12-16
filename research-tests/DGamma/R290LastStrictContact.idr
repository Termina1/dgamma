module DGamma.R290LastStrictContact

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R286OriginalBegin

%default total
%unbound_implicits off

||| Select the last strict cell by the measured left body width. The
||| supplied BlockBefore identifies the physical gap, not an already
||| scheduled contact. Its zero width puts the resulting hit immediately
||| before the actual right opening; an empty strict body has no hit.
public export
0 r290LastStrictContact :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (ordered : BlockBefore name key world error value nameEq keyEq source leftOwner rightOwner left right) ->
  transitionCount (betweenBlocks ordered) = Z ->
  Either (transitionCount (blockBody left) = Z)
    (slot : Nat ** hit : O19OccurrenceAt name key world error value source (transitionCount (prefixToBlockOpening left) + slot) **
      (S slot = transitionCount (blockBody left),
       OccursIn (locatedTransition (atLocation hit)) (blockBody left),
       S (locatedActionOrdinal (atLocation hit)) = locatedActionOrdinal (r286OriginalBegin right)))
r290LastStrictContact {name} {key} {world} {error} {value} {source} left right ordered noGap =
  read (transitionCount (blockBody left)) Refl
  where
    0 openingAtEnd : transitionCount (prefixThroughBlock left) = locatedActionOrdinal (r286OriginalBegin right)
    openingAtEnd = sym (trans (r236OrderCutCount left right ordered)
      (trans (cong (transitionCount (prefixThroughBlock left) +) noGap)
        (plusZeroRightNeutral (transitionCount (prefixThroughBlock left)))))

    0 keep : (slot : Nat) -> S slot = transitionCount (blockBody left) ->
      (hit : O19OccurrenceAt name key world error value source (transitionCount (prefixToBlockOpening left) + slot)) ->
      OccursIn (locatedTransition (atLocation hit)) (blockBody left) ->
      Either (transitionCount (blockBody left) = Z)
        (pos : Nat ** absolute : O19OccurrenceAt name key world error value source (transitionCount (prefixToBlockOpening left) + pos) **
          (S pos = transitionCount (blockBody left),
           OccursIn (locatedTransition (atLocation absolute)) (blockBody left),
           S (locatedActionOrdinal (atLocation absolute)) = locatedActionOrdinal (r286OriginalBegin right)))
    keep slot terminal hit member = Right (slot ** hit ** (terminal, member,
      trans (cong S (atOrdinal hit))
        (trans (plusSuccRightSucc (transitionCount (prefixToBlockOpening left)) slot)
          (trans (cong (transitionCount (prefixToBlockOpening left) +) terminal)
            (trans (sym (r236NativeAppendCount (prefixToBlockOpening left) (blockBody left))) openingAtEnd)))))

    0 embed : (slot : Nat) -> S slot = transitionCount (blockBody left) ->
      O19OccurrenceAt name key world error value (blockBody left) slot ->
      Either (transitionCount (blockBody left) = Z)
        (pos : Nat ** absolute : O19OccurrenceAt name key world error value source (transitionCount (prefixToBlockOpening left) + pos) **
          (S pos = transitionCount (blockBody left),
           OccursIn (locatedTransition (atLocation absolute)) (blockBody left),
           S (locatedActionOrdinal (atLocation absolute)) = locatedActionOrdinal (r286OriginalBegin right)))
    embed slot terminal local = keep slot terminal
      (o19EmbedLocalOrdinal source (prefixToBlockOpening left) (blockBody left) (traceAfterBlock left)
        (r236LocatedNativeSplit left) slot local)
      (o19EmbeddedLocalMember source (prefixToBlockOpening left) (blockBody left) (traceAfterBlock left)
        (r236LocatedNativeSplit left) slot local)

    0 read : (width : Nat) -> transitionCount (blockBody left) = width ->
      Either (transitionCount (blockBody left) = Z)
        (pos : Nat ** absolute : O19OccurrenceAt name key world error value source (transitionCount (prefixToBlockOpening left) + pos) **
          (S pos = transitionCount (blockBody left),
           OccursIn (locatedTransition (atLocation absolute)) (blockBody left),
           S (locatedActionOrdinal (atLocation absolute)) = locatedActionOrdinal (r286OriginalBegin right)))
    read Z exact = Left exact
    read (S slot) exact = embed slot (sym exact)
      (o19SelectOrdinal (blockBody left) slot (replace {p = LT slot} (sym exact) reflexive))
