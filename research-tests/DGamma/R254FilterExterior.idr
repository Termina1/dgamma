module DGamma.R254FilterExterior

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.Metatheory
import DGamma.R254LifeBy
import DGamma.R254LifeByVerdict
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Filtering the authentic prefix or suffix by an absent lifecycle owner
||| yields no labels, even if its external registration is in that exterior.
public export
0 r254FilterExterior :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (actor : name) -> {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> NoLifecycleBy actor trace ->
  filter (r254LifeBy eq actor) (o19ActionWord trace) = []
r254FilterExterior eq actor NoTransitions NoLifecycleByEnd = Refl
r254FilterExterior eq actor (MoreTransitions step rest) (NoLifecycleByStep _ _ foreign tail) =
  case r254LifeByVerdict eq actor (transitionAction step) of
    Left ((life, owner), _) => void (foreign life (trans (o19TransitionActorOwner step) owner))
    Right (_, skipped) => rewrite skipped in r254FilterExterior eq actor rest tail
