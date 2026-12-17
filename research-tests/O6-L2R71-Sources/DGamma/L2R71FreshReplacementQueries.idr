module DGamma.L2R71FreshReplacementQueries

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R71FreshInsertAcrossReplace

%default total
%unbound_implicits off

||| Pointwise provider observations across a native fresh insertion when
||| both sides subsequently replace the same foreign actor. The replacement
||| representations are supplied by the actual Begin shapes at the consumer.
export
0 freshReplacementQueries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor, inserted : name) ->
  (0 foreign : Not (actor = inserted)) ->
  (parent : Parent name) -> (component : Component key value world error) ->
  (a, b : SystemState name key value world error) -> (payload : Fiber name key value world error) ->
  (0 actual : checkedApplyAction @{ne} @{ke} (OInsert inserted parent component) a = Just (OInsertTag, b)) ->
  (left, right : Registry name key value world error) ->
  (0 oldRows : bindings left = replaceEntries @{ne} actor payload (bindings (registry a))) ->
  (0 newRows : bindings right = replaceEntries @{ne} actor payload (bindings (registry b))) ->
  ((wanted : key) -> providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted right =
                     providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted left,
   (provider : name) -> (wanted : key) ->
     valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted right =
     valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted left)
freshReplacementQueries {name} {key} {world} {error} {value} ne ke actor inserted foreign parent component a b payload actual
    left right oldRows newRows =
  case freshInsertAcrossReplace ne ke actor inserted foreign parent component a b payload actual of
    (absent ** exact) =>
      (\wanted => trans (providerRows wanted right (insertBinding @{ne} inserted (freshFiber component parent)
          (replaceBinding @{ne} actor payload (registry a)) absent) (trans newRows (trans (sym (replaceRows (registry b))) exact)))
        (trans (providerOfInactiveInsert {name} {key} {world} {error} {value} ne ke wanted inserted component parent
          (replaceBinding @{ne} actor payload (registry a)) absent)
          (providerRows wanted (replaceBinding @{ne} actor payload (registry a)) left
            (trans (replaceRows (registry a)) (sym oldRows)))),
       \provider, wanted => trans (valueRows provider wanted right (insertBinding @{ne} inserted (freshFiber component parent)
          (replaceBinding @{ne} actor payload (registry a)) absent) (trans newRows (trans (sym (replaceRows (registry b))) exact)))
        (trans (valueFromProviderInactiveInsert {name} {key} {world} {error} {value} ne ke provider wanted inserted component parent
          (replaceBinding @{ne} actor payload (registry a)) absent)
          (valueRows provider wanted (replaceBinding @{ne} actor payload (registry a)) left
            (trans (replaceRows (registry a)) (sym oldRows)))))
  where
    Cells : Type
    Cells = Registry name key value world error

    0 replaceRows : (cells : Cells) -> bindings (replaceBinding @{ne} actor payload cells) =
      replaceEntries @{ne} actor payload (bindings cells)
    replaceRows (MkCoeffectContext entries unique) = Refl

    0 providerRows : (wanted : key) -> (before, after : Cells) -> (0 rows : bindings before = bindings after) ->
      providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted before =
      providerOf @{ne} @{ke} {name} {key} {world} {error} {value} wanted after
    providerRows wanted (MkCoeffectContext entries _) (MkCoeffectContext other _) rows =
      cong (providerIn @{ne} @{ke} {name} {key} {world} {error} {value} wanted) rows

    0 valueRows : (provider : name) -> (wanted : key) -> (before, after : Cells) ->
      (0 rows : bindings before = bindings after) ->
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted before =
      valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted after
    valueRows provider wanted (MkCoeffectContext entries leftProof) (MkCoeffectContext other rightProof) rows =
      case rows of Refl => sameLookup rightProof (lookupEntries @{ne} provider entries) Refl
      where
        0 sameLookup : (uniq : UniqueKeys (bindingKeys entries)) -> (seen : Maybe (Fiber name key value world error)) ->
          (0 read : lookupEntries @{ne} provider entries = seen) ->
          valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted (MkCoeffectContext entries leftProof) =
          valueFromProvider @{ne} @{ke} {name} {key} {world} {error} {value} provider wanted (MkCoeffectContext entries uniq)
        sameLookup uniq Nothing read = rewrite read in Refl
        sameLookup uniq (Just fiber) read = rewrite read in Refl
