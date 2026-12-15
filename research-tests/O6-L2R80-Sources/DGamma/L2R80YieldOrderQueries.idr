module DGamma.L2R80YieldOrderQueries

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R80LookupOppositeHeads

%default total
%unbound_implicits off

||| The actual ordered registries need not agree. The two inactive heads
||| do not affect provider order, and distinct keys preserve lookup and
||| hence each committed-provider table read.
export
0 yieldOrderQueries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (left, right : name) -> (0 distinct : Not (left = right)) ->
  (leftParent, rightParent : Parent name) -> (leftComp, rightComp : Component key value world error) ->
  (base : List (Binding name (\_ => Fiber name key value world error))) ->
  (a, b : Registry name key value world error) ->
  (0 rowsA : bindings a = Bind left (freshFiber leftComp leftParent) :: Bind right (freshFiber rightComp rightParent) :: base) ->
  (0 rowsB : bindings b = Bind right (freshFiber rightComp rightParent) :: Bind left (freshFiber leftComp leftParent) :: base) ->
  ((query : name) -> lookupFiber @{ne} {name} {key} {world} {error} {value} query b = lookupFiber @{ne} {name} {key} {world} {error} {value} query a,
   (wanted : key) -> providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted b =
                      providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted a,
   (provider : name) -> (wanted : key) -> valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted b =
     valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted a)
yieldOrderQueries {name} {key} {world} {error} {value} ne ke left right distinct lp rp lc rc base
    (MkCoeffectContext entriesA uniqueA) (MkCoeffectContext entriesB uniqueB) rowsA rowsB =
  (lookupFrame, \wanted => trans (cong (providerIn @{ne} @{ke} {name} {key} {world} {error} {value} wanted) rowsB)
    (trans (providers wanted) (cong (providerIn @{ne} @{ke} {name} {key} {world} {error} {value} wanted) (sym rowsA))),
   \provider, wanted => valueRead provider wanted (lookupEntries @{ne} provider entriesB) Refl)
  where
    0 lookupFrame : (query : name) -> lookupEntries @{ne} query entriesB = lookupEntries @{ne} query entriesA
    lookupFrame query = trans (cong (lookupEntries @{ne} query) rowsB)
      (trans (sym (lookupOppositeHeads ne query left right (freshFiber lc lp) (freshFiber rc rp) base distinct))
        (cong (lookupEntries @{ne} query) (sym rowsA)))

    0 providers : (wanted : key) ->
      providerIn @{ne} @{ke} {name} {key} {world} {error} {value} wanted
        (Bind right (freshFiber rc rp) :: Bind left (freshFiber lc lp) :: base) =
      providerIn @{ne} @{ke} {name} {key} {world} {error} {value} wanted
        (Bind left (freshFiber lc lp) :: Bind right (freshFiber rc rp) :: base)
    providers wanted = Refl

    0 valueRead : (provider : name) -> (wanted : key) -> (seen : Maybe (Fiber name key value world error)) ->
      (0 atB : lookupEntries @{ne} provider entriesB = seen) ->
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted (MkCoeffectContext entriesB uniqueB) =
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted (MkCoeffectContext entriesA uniqueA)
    valueRead provider wanted Nothing atB = rewrite atB in rewrite trans (sym (lookupFrame provider)) atB in Refl
    valueRead provider wanted (Just row) atB = rewrite atB in rewrite trans (sym (lookupFrame provider)) atB in Refl
