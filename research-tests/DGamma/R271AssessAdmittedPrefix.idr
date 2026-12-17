module DGamma.R271AssessAdmittedPrefix

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263SourceBodyCut
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266OpeningHistory
import DGamma.R267CheckedForPrefix
import DGamma.R267MappedForPrefix
import DGamma.R269PrefixAdmission
import DGamma.R270ReadPrefixWindow
import DGamma.R270WindowForPrefix
import DGamma.R271AssessmentForPrefix
import DGamma.R271AssessPrefixWindow
import DGamma.R271KeysForPrefix
import DGamma.R271ReadPrefixKeys

%default total
%unbound_implicits off

||| On the R269-admitted prefix, use the actual R270 join, the exact
||| per-birth key readback on that join and its conditional assessment.
||| This is neither admission of a raw run nor placement of a root.
public export
0 r271AssessAdmittedPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  (front : Transitions initial start) -> transitionCount front + length word = S (targetRootOrdinal interval) ->
  transitionCount front = S (S sourceAt) ->
  {body : Transitions start end} -> (outside : Transitions end (cursorFinal (rootCursor packet))) ->
  appendTransitions front (appendTransitions body outside) = cursorTrace (rootCursor packet) ->
  {cut : R263SourceBodyCut body word} -> (original : R264SourceFinish nameEq keyEq owner cut) ->
  (walk : R266ContinuationFor (targetRootCursor interval) original) ->
  (cells : R267MappedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk) ->
  R267CheckedForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells ->
  R269PrefixAdmission (targetRootCursor interval) original walk ->
  (window : R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells **
   (keys : R271KeysForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells **
    R271AssessmentForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells window keys))
r271AssessAdmittedPrefix {packet} interval front contact startAt outside split original walk cells checked admitted =
  atWindow (r270ReadPrefixWindow interval front contact original walk cells admitted)
  where
    0 atWindow : (observed : R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells) ->
      (window : R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells **
       (keys : R271KeysForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells **
        R271AssessmentForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells window keys))
    atWindow observed = (observed ** atKeys (r271ReadPrefixKeys interval front contact startAt outside split original walk cells admitted observed))
      where
        0 atKeys : (reported : R271KeysForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells) ->
          (keys : R271KeysForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells **
           R271AssessmentForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells observed keys)
        atKeys reported = (reported ** r271AssessPrefixWindow packet (targetRootCursor interval)
          (r266OpeningHistory (targetTerminal interval)) front original walk cells checked observed reported)
