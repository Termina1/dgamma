module DGamma.L2R69ReadNativeSite

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R69LocatedActionAtSameSlot
import DGamma.L2R69NativeActionSites
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Upgrade ordinal membership to membership of the complete action.
||| The selected row supplies only an action observation at that slot;
||| it cannot substitute its dependent cut for the caller's cut.
export
0 readNativeSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {run : Transitions initial final} ->
  (sites : List (Nat, Action name key value world error)) -> (0 native : NativeActionSites run sites) ->
  {action : Action name key value world error} -> (query : LocatedActionOccurrence action run) ->
  (slot : Nat) -> (0 exact : locatedActionOrdinal query = slot) ->
  (0 member : Elem slot (map fst sites)) -> Elem (slot, action) sites
readNativeSite [] NoNativeSites query slot exact member = absurd member
readNativeSite ((at, label) :: later) (NativeSite known atSlot rest) query _ exact Here =
  replace {p = \checked => Elem (at, checked) ((at, label) :: later)}
    (sym (locatedActionAtSameSlot known query (trans exact (sym atSlot)))) Here
readNativeSite ((at, label) :: later) (NativeSite known atSlot rest) query slot exact (There member) =
  There (readNativeSite later rest query slot exact member)
