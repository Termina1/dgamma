module DGamma.R271ReadPrefixKeys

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
import DGamma.R264AttachedCut
import DGamma.R264CoreCut
import DGamma.R264FirstBundleRoot
import DGamma.R264InteriorSource
import DGamma.R264SourceFinish
import DGamma.R266ContinuationFor
import DGamma.R266OpeningHistory
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R267BundleCells
import DGamma.R267MappedForPrefix
import DGamma.R267OpenFirstBundle
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268ReadOwner
import DGamma.R268RibbonFromMapped
import DGamma.R269LocatedSweep
import DGamma.R269PrefixAdmission
import DGamma.R269WalkAdmission
import DGamma.R270OwnerImageRead
import DGamma.R270WindowForPrefix
import DGamma.R271KeyReasons
import DGamma.R271KeysForPrefix
import DGamma.R271ReadStrictWindowKeys

%default total
%unbound_implicits off

||| Use the original cursor's actual core split and the reached cursor
||| of the same admitted walk, with no reexecution or release search.
public export
0 r271ReadPrefixKeys : {name, key, world, error : Type} -> {value : key -> Type} ->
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
  R269PrefixAdmission (targetRootCursor interval) original walk ->
  R270WindowForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells ->
  R271KeysForPrefix packet (targetRootCursor interval) (r266OpeningHistory (targetTerminal interval)) front original walk cells
r271ReadPrefixKeys interval front contact startAt outside split (R264BareSourceFinish _) walk cells admission window = ()
r271ReadPrefixKeys interval front contact startAt outside split (R264AttachedSourceFinish _ _ _ _ (R264CoincidentBoundary _ _ _) _)
    walk cells admission window = ()
r271ReadPrefixKeys {packet} interval front contact startAt outside split
    (R264AttachedSourceFinish core bundle _ _ (R264StrictInterior inside) firstRoot) walk cells admission window =
  r271ReadStrictWindowKeys front core (appendTransitions bundle outside)
    (trans (cong (appendTransitions front) (sym (appendTransitionsAssociative core bundle outside))) split)
    (cursorBundle (rootCursor packet)) (cursorUnique (rootCursor packet)) (innerCoreCut inside) contact walk
    (r269LocatedSweep interval walk admission) startAt firstRoot cells window
