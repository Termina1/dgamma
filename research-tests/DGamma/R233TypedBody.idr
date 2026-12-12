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
