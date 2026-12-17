module DGamma.R247ThirdReachedReleaseSite

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R236NativeTape
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift a removal independently located on the reached pre-terminal core
||| through the exact third native decomposition. The global control owns
||| the very same pre-state, not an observationally equivalent row.
public export
0 r247ThirdReachedReleaseSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, coreStart, cut, oldTailStart, originalEnd, reachedEnd : SystemState name key value world error} ->
  {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {owner, actor, root : name} -> {component : Component key value world error} ->
  {reached : Transitions initial reachedEnd} ->
  {segments : R242ThreeSegments name key world error value nameEq keyEq (appendTransitions earlier core)
    originalTail actor root component reached} ->
  (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component segments) ->
  (release : AttachedRelease name key world error value nameEq owner (ownerBeforeLast (terminalBoundary node)) component) ->
  (hit : LocatedActionOccurrence (ORemove (releasedChild release)) (swappedTrace (terminalResult node)) **
    (actionBeforeState hit = actionBeforeState (releaseOccurrence release),
     locatedActionOrdinal hit = transitionCount earlier + locatedActionOrdinal (releaseOccurrence release),
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition (releaseOccurrence release))))
r247ThirdReachedReleaseSite {name} {key} {world} {error} {value} {earlier} node release =
  lift (releaseOccurrence release)
  where
    0 lift : (local : LocatedActionOccurrence (ORemove (releasedChild release)) (ownerBeforeLast (terminalBoundary node))) ->
      (hit : LocatedActionOccurrence (ORemove (releasedChild release)) (swappedTrace (terminalResult node)) **
        (actionBeforeState hit = actionBeforeState local,
         locatedActionOrdinal hit = transitionCount earlier + locatedActionOrdinal local,
         transitionTag (locatedTransition hit) = transitionTag (locatedTransition local)))
    lift (MkLocatedActionOccurrence b a inside removal suffix label localSplit) =
      embed (MoreTransitions (movedRight (terminalDiamond node))
        (MoreTransitions (movedLeft (terminalDiamond node)) (replayedSuffix (terminalResult node)))) Refl
      where
        0 embed :
          (later : Transitions (ownerTerminalBefore (terminalBoundary node)) (replayedFinal (terminalResult node))) ->
          later = MoreTransitions (movedRight (terminalDiamond node))
            (MoreTransitions (movedLeft (terminalDiamond node)) (replayedSuffix (terminalResult node))) ->
          (hit : LocatedActionOccurrence (ORemove (releasedChild release)) (swappedTrace (terminalResult node)) **
            (actionBeforeState hit = b, locatedActionOrdinal hit = transitionCount earlier + transitionCount inside,
             transitionTag (locatedTransition hit) = transitionTag removal))
        embed later observed = (MkLocatedActionOccurrence b a (appendTransitions earlier inside) removal (appendTransitions suffix later) label
          (trans (appendTransitionsAssociative earlier inside (MoreTransitions removal (appendTransitions suffix later)))
            (trans (cong (appendTransitions earlier) (trans (sym (appendTransitionsAssociative inside (MoreTransitions removal suffix) later))
              (cong (\segment => appendTransitions segment later) localSplit)))
              (trans (sym (appendTransitionsAssociative earlier (ownerBeforeLast (terminalBoundary node)) later))
                (trans (cong (appendTransitions (appendTransitions earlier (ownerBeforeLast (terminalBoundary node)))) observed)
                  (sym (swappedDecomposition (terminalResult node))))))) **
          (Refl, r236NativeAppendCount earlier inside, Refl))
