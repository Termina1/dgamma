module DGamma.L2R35SurvivingBirth

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Carry a physical generated-registration occurrence through an actual
||| appended trace. The shared, actor, freshness cut and ordinal are retained.
export
0 carryGeneratedRegistration : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, cut, end : SystemState name key value world error} ->
  {0 child, parent : name} -> {0 comp : Component key value world error} ->
  {0 shared : Transitions first cut} -> (suffix : Transitions cut end) ->
  (birth : LocatedGeneratedRegistration child parent comp shared) ->
  (result : LocatedGeneratedRegistration child parent comp (appendTransitions shared suffix) **
    (registrationOrdinal result = registrationOrdinal birth,
     registrationBefore result = registrationBefore birth))
carryGeneratedRegistration suffix (MkLocatedGeneratedRegistration before after earlier edge rest tag exact) =
  (MkLocatedGeneratedRegistration before after earlier edge (appendTransitions rest suffix) tag
    (trans (sym (appendTransitionsAssociative earlier (MoreTransitions edge rest) suffix))
      (cong (\run => appendTransitions run suffix) exact)) ** (Refl, Refl))
