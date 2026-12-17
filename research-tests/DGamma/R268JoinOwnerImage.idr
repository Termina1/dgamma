module DGamma.R268JoinOwnerImage

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268AppendReadWord
import DGamma.R268BeforeMeasured
import DGamma.R268BoundaryObservation
import DGamma.R268ContiguousRibbon
import DGamma.R268EdgeWord
import DGamma.R268ImageIssue
import DGamma.R268ImageRibbon
import DGamma.R268JoinCuts
import DGamma.R268JoinTail
import DGamma.R268NativeCut
import DGamma.R268OwnerBoundary
import DGamma.R268ReadOnEqualSuffix
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R268TerminalOwner
import DGamma.R268WindowVerdict

%default total
%unbound_implicits off

||| Compose the two reads only on full image adjacency and a genuinely
||| shared owner/image boundary. This produces a split of an existing
||| suffix, not an attached-grammar proof or a new replay.
public export
0 r268JoinOwnerImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, at, crossed : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (terminal : R266ResidualTerminal old) ->
  (remaining : R268TerminalOwner core crossed terminal) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {imageAt : Nat} -> {points : List Nat} ->
  (first : R239MeasuredSite request tag imageAt (cursorTrace (rootCursor (terminalRoot terminal)))) ->
  (tail : R268ImageRibbon (cursorTrace (rootCursor (terminalRoot terminal))) points) ->
  R268OwnerBoundary terminal remaining first -> R268WindowVerdict (R268ImageThen first tail) ->
  Maybe (R268ReadWord (cutBack (r268AfterMeasured (rootSite (terminalRoot terminal))))
    (r268EdgeWord (cutBack (originalOwnerSplit remaining)) ++ r268RibbonWord (R268ImageThen first tail)))
r268JoinOwnerImage terminal remaining first tail boundary (Left issue) = Nothing
r268JoinOwnerImage terminal remaining first tail boundary (Right (_, bundle)) = case imageVsOwner boundary of
  R268ImageBeforeCut _ => Nothing
  R268ImageAfterCut _ _ => Nothing
  R268ImageAtCut _ same => Just (r268AppendReadWord (coveredOwner boundary)
    (r268ReadOnEqualSuffix (trans (sym (r268JoinTail (r268AfterMeasured (rootSite (terminalRoot terminal)))
      (readSplit (coveredOwner boundary)))) same) bundle))
