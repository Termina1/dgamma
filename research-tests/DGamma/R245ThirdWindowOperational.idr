module DGamma.R245ThirdWindowOperational

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R222SerialCheckedReplay
import DGamma.R242Segments
import DGamma.R243OwnerBoundary
import DGamma.R244TerminalSwap
import DGamma.R244TerminalFinite
import DGamma.R244ThirdSuffixWord
import DGamma.R245ReplayCutFactorization
import DGamma.R245ThirdWindowCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Compose the real two-node prefix with the actual terminal node at its
||| explicit cut. On that exact reached tape, every action origin factors
||| through the terminal seal and the prior replay, with the exact native
||| Finish/root/rest suffix word retained. No fourth crossing is asserted.
public export
0 r245ThirdWindowOperational :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, coreStart, cut, oldTailStart, originalEnd : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {earlier : Transitions initial coreStart} -> {core : Transitions coreStart cut} ->
  {originalTail : Transitions oldTailStart originalEnd} -> {actor, root : name} -> {component : Component key value world error} ->
  (window : R245ThirdWindowCut name key world error value protocol nameEq keyEq source earlier core originalTail actor root component) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source (swappedTrace (terminalResult (windowThirdNode window))) **
    (finiteAdjacentSwapNodeCount chain = 3,
     macroNativeWord (replayedSuffix (terminalResult (windowThirdNode window))) =
       LAdvance actor :: OInsert root Root component :: macroNativeWord originalTail,
     {action : Action name key value world error} ->
     (hit : LocatedActionOccurrence action (swappedTrace (terminalResult (windowThirdNode window)))) ->
     replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) hit =
       replayActionOrigin (finiteDerivationOccurrenceCorrespondence (windowRootSteps window))
         (replayActionOrigin (swappedOccurrenceCorrespondence (terminalResult (windowThirdNode window))) hit)))
r245ThirdWindowOperational {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    {earlier} {core} {originalTail} {actor} {root} {component} window =
  case r245ReplayCutFactorization (windowRootSteps window)
    (r244TerminalFinite (windowSecondTape window) (windowSecondSegments window) (windowThirdNode window)) of
    (_, _, actions, _) =>
      (o19AppendFinite (windowRootSteps window)
        (r244TerminalFinite (windowSecondTape window) (windowSecondSegments window) (windowThirdNode window)) **
       (trans (o19AppendFiniteCount (windowRootSteps window)
           (r244TerminalFinite (windowSecondTape window) (windowSecondSegments window) (windowThirdNode window)))
         (cong2 (+) (windowRootStepCount window) (one (windowThirdNode window))),
        r244ThirdSuffixWord (windowSecondSegments window) (windowThirdNode window),
        \hit => trans (actions hit) (cong (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (windowRootSteps window)))
          (seal (windowThirdNode window) hit))))
  where
    0 one : (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component (windowSecondSegments window)) ->
      finiteAdjacentSwapNodeCount (r244TerminalFinite (windowSecondTape window) (windowSecondSegments window) node) = 1
    one (MkR244TerminalSwap _ _ _ _) = Refl

    0 seal : (node : R244TerminalSwap name key world error value protocol nameEq keyEq earlier core originalTail actor root component (windowSecondSegments window)) ->
      {action : Action name key value world error} ->
      (hit : LocatedActionOccurrence action (swappedTrace (terminalResult node))) ->
      replayActionOrigin (finiteDerivationOccurrenceCorrespondence
        (r244TerminalFinite (windowSecondTape window) (windowSecondSegments window) node)) hit =
        replayActionOrigin (swappedOccurrenceCorrespondence (terminalResult node)) hit
    seal (MkR244TerminalSwap _ _ _ _) hit = Refl
