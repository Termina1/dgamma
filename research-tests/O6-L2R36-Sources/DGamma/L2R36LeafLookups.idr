module DGamma.L2R36LeafLookups

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| At an untouched name every lookup, including absence, survives the
||| actual checked steps. The operational local-update projection supplies
||| both write footprints; no expected final snapshot is used.
export
0 leafLifeForeignLookup : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (selected : name) -> (0 untouched : Not (Elem selected roster)) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster start end) ->
  lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry end) = lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry start)
leafLifeForeignLookup ne ke selected untouched LeafLifeDone = Refl
leafLifeForeignLookup {name} {key} {world} {error} {value} ne ke {start} selected untouched
    (LeafLifeThen {later = actors} {opened} {finished} actor starts finishes later) =
  trans (leafLifeForeignLookup {name} {key} {world} {error} {value} ne ke selected (\occurs => untouched (There occurs)) later)
    (trans (foreign (LAdvance actor) LFinishTag opened finished finishes Refl)
      (foreign (LBegin actor) LBeginTag start opened starts Refl))
  where
    0 distinct : Not (selected = actor)
    distinct eq = untouched (replace {p = \n => Elem n (actor :: actors)} (sym eq) Here)
    0 foreign : (action : Action name key value world error) -> (tag : RuleTag) ->
      (before, after : SystemState name key value world error) ->
      (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
      (0 owner : actionOwner action = actor) ->
      lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry after) = lookupFiber {name} {key} {world} {error} {value} @{ne} selected (registry before)
    foreign action tag before after checked owner =
      systemLocalUpdateForeign ne selected (actionOwner action) (\eq => distinct (trans eq owner))
        before after (applyActionLocalUpdate ne ke action before after tag
          (checkedActionProjects ne ke action before after tag checked))
