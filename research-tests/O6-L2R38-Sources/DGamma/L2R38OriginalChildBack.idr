module DGamma.L2R38OriginalChildBack

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R36LeafLookups
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| An occupied final ChildOf cannot be this opened root. Its exact old
||| lookup is observed from the actual foreign-cell transition frame.
export
0 originalChildBackAcrossRoot : {0 before, after : SystemState Nat Bool (\key => Unit) Unit String} ->
  (actor : Nat) -> (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] before after) ->
  (rootCell : Fiber Nat Bool (\key => Unit) Unit String) -> (0 rooted : fiberParent rootCell = Root) ->
  (0 observed : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} actor (registry after) = Just rootCell) ->
  (n, parent : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} n (registry after) = Just fiber) -> (0 declared : fiberParent fiber = ChildOf parent) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    @{fst fixtureDictionaries} n (registry before) = Just fiber
originalChildBackAcrossRoot actor life rootCell rooted observed n parent fiber found declared =
  case decEq @{fst fixtureDictionaries} n actor of
    Yes Refl => absurd (impossibleParent (trans (sym rooted) (trans (cong fiberParent (justInjective (trans (sym observed) found))) declared)))
    No different => trans (sym (leafLifeForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) n (outside different) life)) found
  where
    0 impossibleParent : Root = ChildOf parent -> Void
    impossibleParent Refl impossible
    0 outside : {0 selected : Nat} -> (0 distinct : Not (selected = actor)) -> Elem selected [actor] -> Void
    outside distinct Here = distinct Refl
    outside distinct (There later) = absurd later
