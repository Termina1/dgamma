module DGamma.CP5L3R60EpisodeStartPath

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RecoveryModelTrace
import DGamma.CP4TerminalRecovery
import DGamma.CP5L3R56BeginProjection
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56InactivePathFromEmpty
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Reach precisely the stamped checked Begin from the empty original.
||| R56 may recover earlier closed episodes on their *physical prefix*,
||| not on the retained projection or on a fabricated aligned tape.
public export
0 l3r60EpisodeStartPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first cut} -> (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole physical) ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  TraceIndependent name key world error value keyEq whole ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} first)
    (projectEffectState @{nameEq} (actionAfterState (episodeBegin stamp)))
l3r60EpisodeStartPath {name} {key} {world} {error} {value} {nameEq} {keyEq} {actor} {whole}
    stamp empty aligned independent =
  case alignedAppendSplit (beforeActionOccurrence (episodeBegin stamp))
      (MoreTransitions (locatedTransition (episodeBegin stamp)) (afterActionOccurrence (episodeBegin stamp)))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq}
        (sym (actionOccurrenceDecomposition (episodeBegin stamp))) aligned) of
    (priorAligned, _) =>
      case lBeginBoundary nameEq keyEq actor (actionBeforeState (episodeBegin stamp)) (actionAfterState (episodeBegin stamp))
          LBeginTag (beginEquation (episodeBeginCheck stamp)) of
        (_, inactive, _) => l3r56ComposePath
          (l3r56InactivePathFromEmpty nameEq keyEq actor whole empty priorAligned
            (\edge, occurs => replace {p = OccursIn edge} (actionOccurrenceDecomposition (episodeBegin stamp))
              (appendLeftOccurrenceEmbedding (beforeActionOccurrence (episodeBegin stamp))
                (MoreTransitions (locatedTransition (episodeBegin stamp)) (afterActionOccurrence (episodeBegin stamp))) edge occurs))
            independent inactive)
          (L3R56Bridge (l3r56BeginProjection nameEq keyEq actor (episodeBeginCheck stamp)) L3R56Stay)
