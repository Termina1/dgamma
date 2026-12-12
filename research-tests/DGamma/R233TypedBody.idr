module DGamma.R233TypedBody

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R222MacroOccurrence
import DGamma.CP5O19ExpandedCartesianSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import Data.Fin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A body occurrence is a real whole-run occurrence at the opening
||| prefix plus its local ordinal. The actual transition tag survives.
export
0 r233BodyOccurrenceOnRun :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  {action : Action name key value world error} ->
  (local : LocatedActionOccurrence action (blockBody block)) ->
  (hit : LocatedActionOccurrence action run **
    (locatedActionOrdinal hit = transitionCount (prefixToBlockOpening block) + locatedActionOrdinal local,
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition local)))
r233BodyOccurrenceOnRun run block local = o19EmbedLocatedTagged run (prefixToBlockOpening block)
  (blockBody block) (traceAfterBlock block)
  (trans (appendTransitionsAssociative (traceBeforeBlock block)
    (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
    (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)) local

||| Read an actual body's native label and rule tag at a bounded slot.
||| Keep the dependent occurrence returned by the native split.
export
0 r233ReadNativePayload :
  {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (run : Transitions first last) -> (slot : Fin (transitionCount run)) ->
  (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (tag : RuleTag) ->
  r220ProjectedEdge run slot = (action, tag) ->
  (hit : LocatedActionOccurrence action run **
    (locatedActionOrdinal hit = finToNat slot, transitionTag (locatedTransition hit) = tag))
r233ReadNativePayload run slot action tag expected = case r220LocatePayload run slot of
  (label ** hit ** (ordinal, payload)) => case trans payload expected of
    Refl => (hit ** (ordinal, Refl))

||| Read a typed physical body slot using its absolute ordinal, not an
||| independent lookup of the same label elsewhere on the full run.
export
0 r233ReadBlockPayload :
  {owner : Nat} -> {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (run : Transitions first last) ->
  (block : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) owner run) ->
  (slot : Fin (transitionCount (blockBody block))) -> (point : Nat) ->
  (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (tag : RuleTag) ->
  transitionCount (prefixToBlockOpening block) + finToNat slot = point ->
  r220ProjectedEdge (blockBody block) slot = (action, tag) ->
  (hit : LocatedActionOccurrence action run **
    (locatedActionOrdinal hit = point, transitionTag (locatedTransition hit) = tag))
r233ReadBlockPayload run block slot point action tag at payload =
  case r233ReadNativePayload (blockBody block) slot action tag payload of
    (local ** (ordinal, localTag)) => case r233BodyOccurrenceOnRun run block local of
      (hit ** (lifted, wholeTag)) => (hit **
        (trans lifted (trans (cong (transitionCount (prefixToBlockOpening block) +) ordinal) at),
         trans wholeTag localTag))

||| Observe the kernel's own forward image, retaining its label index and
||| checking its physical slot against the native reached read. No equality
||| of dependent occurrences or replacement of arrivedOccurrence is used.
export
0 r233MacroControlAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, sourceFinal, reachedFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
  (rho : NameBijection name) -> (pi : NameBijection Nat) ->
  (edge : MacroOccurrenceTransport name key world error value rho pi source reached) ->
  {from, to : Action name key value world error} -> (oldPoint, newPoint : Nat) -> (tag : RuleTag) ->
  (origin : (hit : LocatedActionOccurrence from source **
    (locatedActionOrdinal hit = oldPoint, transitionTag (locatedTransition hit) = tag))) ->
  (target : (hit : LocatedActionOccurrence to reached **
    (locatedActionOrdinal hit = newPoint, transitionTag (locatedTransition hit) = tag))) ->
  macroRenameAction (renameForward rho) from = to -> renameForward pi oldPoint = newPoint ->
  (arrived : LocatedActionOccurrence to reached **
    (locatedActionOrdinal arrived = newPoint,
     transitionTag (locatedTransition arrived) = tag,
     locatedActionOrdinal arrived = locatedActionOrdinal (DPair.fst target)))
r233MacroControlAt {reached} rho pi edge oldPoint newPoint tag (origin ** (originAt, originTag))
  (target ** (targetAt, targetTag)) label position = case toMacroRight edge origin of
    MkMacroImage _ observed observedLabel observedAt observedTag =>
      case r221RelabelLocation reached observed (trans observedLabel label) of
        (typed ** (typedAt, typedTag)) => finish typed
          (trans typedAt (trans observedAt (trans (cong (renameForward pi) originAt) position)))
          (trans typedTag (trans observedTag originTag))
  where
    0 finish : (typed : LocatedActionOccurrence to reached) ->
      locatedActionOrdinal typed = newPoint -> transitionTag (locatedTransition typed) = tag ->
      (arrived : LocatedActionOccurrence to reached **
        (locatedActionOrdinal arrived = newPoint, transitionTag (locatedTransition arrived) = tag,
         locatedActionOrdinal arrived = locatedActionOrdinal target))
    finish typed at rule = (typed ** (at, rule, trans at (sym targetAt)))

||| Adding a checked terminal segment preserves the actual earlier birth,
||| including its ordinal. All front and selected transition data are kept.
export
0 r233KeepOccurrenceOnAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (before : Transitions first middle) -> (after : Transitions middle last) ->
  {action : Action name key value world error} ->
  (old : LocatedActionOccurrence action before) ->
  (hit : LocatedActionOccurrence action (appendTransitions before after) **
    (locatedActionOrdinal hit = locatedActionOrdinal old,
     transitionTag (locatedTransition hit) = transitionTag (locatedTransition old)))
r233KeepOccurrenceOnAppend before after old = o19EmbedLocatedTagged
  (appendTransitions before after) NoTransitions before after Refl old

||| The suffix beyond the end of a finite run has no located action to
||| rename. The bound is derived from the same authentic location.
export
0 r233FixedSuffixPastEnd :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) -> (cut : Nat) -> cut = transitionCount run ->
  (rename : Action name key value world error -> Action name key value world error) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action run) ->
  LTE cut (locatedActionOrdinal hit) -> rename action = action
r233FixedSuffixPastEnd run cut atEnd rename hit beyond = void
  (succNotLTEpred (transitive (o19LocatedOrdinalBound hit)
    (replace {p = \bound => LTE bound (locatedActionOrdinal hit)} atEnd beyond)))
