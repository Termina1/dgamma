module DGamma.L2R71CapabilityPointwise

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Lift a provider-owned value frame (which need not preserve bindings)
||| through one committed view. The frame is probed at its exact provider/key
||| pairs; it does not require either provider to be Active.
export
0 capabilityPointwise : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (a, b : Registry name key value world error) ->
  (0 frame : (provider : name) -> (wanted : key) ->
    valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted a =
    valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted b) ->
  (keys : List key) -> (view : View name keys) ->
  resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} keys view a =
  resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} keys view b
capabilityPointwise ne ke a b frame [] EmptyView = Refl
capabilityPointwise {name} {key} {world} {error} {value} ne ke a b frame (k :: ks) (ProviderView provider tail) =
  observed (valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider k a) Refl
  where
    0 observed : (seen : Maybe (value k)) ->
      (0 atA : valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider k a = seen) ->
      resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} (k :: ks) (ProviderView provider tail) a =
      resolveCommittedValues @{ne} @{ke} {name} {key} {world} {error} {value} (k :: ks) (ProviderView provider tail) b
    observed Nothing atA = rewrite atA in rewrite trans (sym (frame provider k)) atA in Refl
    observed (Just datum) atA = rewrite atA in rewrite trans (sym (frame provider k)) atA in
      cong (map (OneDepValue datum)) (capabilityPointwise ne ke a b frame ks tail)
