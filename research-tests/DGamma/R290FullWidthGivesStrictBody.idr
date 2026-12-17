module DGamma.R290FullWidthGivesStrictBody

import Data.List
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R264EqualWidthSuffix
import DGamma.R273BodyOccurrenceRange
import DGamma.R278ExactOccurrenceSplit
import DGamma.R279BodyOrchestrationAt
import DGamma.R285OriginalRoleHit
import DGamma.R285Sweep
import DGamma.R285SweepSites
import DGamma.R286InitialPending
import DGamma.R288IdentityPaperRoster
import DGamma.R288OriginalPaperAt

%default total
%unbound_implicits off

||| On the original identity-seeded contact sweep, full width covers
||| each strict body edge at its own dependent split. Match the actual
||| serial roster's suffix at that cut, not its membership proof.
public export
0 r290FullWidthGivesStrictBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  S (locatedActionOrdinal (r285OriginalRoleHit role)) = transitionCount (traceBeforeBlock block) ->
  (run : R285Sweep role block (actorBlockTransitionCount block)
    (o19InitialCursor nameEq keyEq protocol source bundle unique) (r286InitialPending bundle unique role)) ->
  length (r285SweepSites run) = actorBlockTransitionCount block ->
  {a, b : SystemState name key value world error} -> (edge : Transition a b) ->
  OccursIn edge (blockBody block) -> (PaperActivationStep edge, transitionActor edge = rightOwner)
r290FullWidthGivesStrictBody {name} {key} {world} {error} {value} {rightOwner} {first} {sourceLast} {source}
    bundle unique role block contact run complete {a} {b} edge member =
  case r278ExactOccurrenceSplit edge (blockBody block) member of
    (front ** suffix ** exact) =>
      case r273BodyOccurrenceRange block (transitionCount (appendTransitions (prefixToBlockOpening block) front))
        (MkLocatedActionOccurrence _ _ front edge suffix Refl exact) (r236NativeAppendCount (prefixToBlockOpening block) front) of
        (slot ** (bounded, at)) => compareAt (appendTransitions (prefixToBlockOpening block) front)
          (appendTransitions suffix (traceAfterBlock block)) (embed front suffix exact)
          (replace {p = R288OriginalPaperAt block} at
            (lookupSerial (actorBlockTransitionCount block) (transitionCount (traceBeforeBlock block)) slot bounded
              (replace {p = \width => All (R288OriginalPaperAt block) (iterateN width S (transitionCount (traceBeforeBlock block)))}
                complete (r288IdentityPaperRoster bundle unique role block contact run))))
  where
    0 lookupSerial : (width, start, slot : Nat) -> LT slot width ->
      All (R288OriginalPaperAt block) (iterateN width S start) ->
      R288OriginalPaperAt block (start + slot)
    lookupSerial (S _) start Z (LTESucc _) (head :: _) =
      replace {p = R288OriginalPaperAt block} (sym (plusZeroRightNeutral start)) head
    lookupSerial (S width) start (S slot) (LTESucc bound) (_ :: tail) =
      replace {p = R288OriginalPaperAt block} (plusSuccRightSucc start slot)
        (lookupSerial width (S start) slot bound tail)

    0 embed : (front : Transitions (blockStart block) a) -> (suffix : Transitions b (blockEnd block)) ->
      appendTransitions front (MoreTransitions edge suffix) = blockBody block ->
      appendTransitions (appendTransitions (prefixToBlockOpening block) front)
        (MoreTransitions edge (appendTransitions suffix (traceAfterBlock block))) = source
    embed front suffix exact =
      trans (appendTransitionsAssociative (prefixToBlockOpening block) front
        (MoreTransitions edge (appendTransitions suffix (traceAfterBlock block))))
        (trans (cong (appendTransitions (prefixToBlockOpening block))
          (trans (sym (appendTransitionsAssociative front (MoreTransitions edge suffix) (traceAfterBlock block)))
            (cong (\segment => appendTransitions segment (traceAfterBlock block)) exact)))
          (r236LocatedNativeSplit block))

    0 compareAt : (front : Transitions first a) -> (tail : Transitions b sourceLast) ->
      appendTransitions front (MoreTransitions edge tail) = source ->
      R288OriginalPaperAt block (transitionCount front) -> (PaperActivationStep edge, transitionActor edge = rightOwner)
    compareAt front tail exact (_ ** hit ** (at, _, paper, owned)) =
      sameHead (locatedTransition hit) (afterActionOccurrence hit) paper owned
        (r264EqualWidthSuffix (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))
          front (MoreTransitions edge tail) (trans (actionOccurrenceDecomposition hit) (sym exact)) at)
      where
        0 sameHead : {x, y : SystemState name key value world error} ->
          (other : Transition x y) -> (rest : Transitions y sourceLast) ->
          PaperActivationStep other -> transitionActor other = rightOwner ->
          the (cut : SystemState name key value world error ** Transitions cut sourceLast) (x ** MoreTransitions other rest) =
            (a ** MoreTransitions edge tail) -> (PaperActivationStep edge, transitionActor edge = rightOwner)
        sameHead _ _ paper owned Refl = (paper, owned)
