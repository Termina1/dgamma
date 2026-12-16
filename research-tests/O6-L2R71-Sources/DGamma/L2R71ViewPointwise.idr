module DGamma.L2R71ViewPointwise

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Unlike a capability, a target query observes the ordered active
||| provider selection, not the committed provider's stored value.
export
0 viewPointwise : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (a, b : Registry name key value world error) ->
  (0 frame : (wanted : key) -> providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted a =
                            providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted b) ->
  (keys : List key) ->
  resolveView @{ne} @{ke} {name} {key} {world} {error} {value} keys a =
  resolveView @{ne} @{ke} {name} {key} {world} {error} {value} keys b
viewPointwise ne ke a b frame [] = Refl
viewPointwise {name} {key} {world} {error} {value} ne ke a b frame (k :: ks) =
  observed (providerOf @{ne} @{ke} {name} {key} {world} {error} {value} k a) Refl
  where
    0 observed : (seen : Maybe name) ->
      (0 atA : providerOf @{ne} @{ke} {name} {key} {world} {error} {value} k a = seen) ->
      resolveView @{ne} @{ke} {name} {key} {world} {error} {value} (k :: ks) a =
      resolveView @{ne} @{ke} {name} {key} {world} {error} {value} (k :: ks) b
    observed Nothing atA = rewrite atA in rewrite trans (sym (frame k)) atA in Refl
    observed (Just provider) atA = rewrite atA in rewrite trans (sym (frame k)) atA in
      cong (map (ProviderView provider)) (viewPointwise ne ke a b frame ks)
