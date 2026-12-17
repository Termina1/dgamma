module DGamma.R257LocatedPrefixWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R254TakeNativePrefix
import Data.List

%default total
%unbound_implicits off

||| Read the exact dependent prefix of a located occurrence in the whole
||| tape's word. The prefix stops before the occurrence itself.
public export
0 r257LocatedPrefixWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action tape) ->
  o19ActionWord (beforeActionOccurrence hit) = take (locatedActionOrdinal hit) (o19ActionWord tape)
r257LocatedPrefixWord tape hit = sym (trans
  (cong (\source => take (locatedActionOrdinal hit) (o19ActionWord source)) (sym (actionOccurrenceDecomposition hit)))
  (r254TakeNativePrefix (beforeActionOccurrence hit) (MoreTransitions (locatedTransition hit) (afterActionOccurrence hit))))
