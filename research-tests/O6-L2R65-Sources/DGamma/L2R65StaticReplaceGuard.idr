module DGamma.L2R65StaticReplaceGuard

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Static component identity suffices to frame a declaration guard across
||| a replacement in an ordered list. No equality of fiber tables is used.
export
0 staticReplaceGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (claim : CoeffectSpec key) -> (changed : name) ->
  (old, next : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  (0 occupied : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} changed entries = Just old) ->
  (0 same : fiberComponent next = fiberComponent old) ->
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{ke} claim
    (replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} changed next entries) =
  provisionsDisjointFrom {name} {key} {value} {world} {error} @{ke} claim entries
staticReplaceGuard ne ke claim changed old next [] occupied same = Refl
staticReplaceGuard {name} {key} {value} {world} {error} ne ke claim changed old next
  (Bind actor row :: rest) occupied same = observe (decEq @{ne} changed actor) Refl
  where
    Item : Type
    Item = Binding name (FiberAt name key value world error)

    Guard : List Item -> Bool
    Guard = provisionsDisjointFrom {name} {key} {value} {world} {error} @{ke} claim

    0 atHit : (a, b : name) -> (equal : a = b) -> (0 read : decEq @{ne} a b = Yes equal) ->
      replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} a next (Bind b row :: rest) = Bind a next :: rest
    atHit a _ Refl read = rewrite read in Refl

    0 observe : (choice : Dec (changed = actor)) -> (0 read : decEq @{ne} changed actor = choice) ->
      Guard (replaceEntries @{ne} changed next (Bind actor row :: rest)) = Guard (Bind actor row :: rest)
    observe (Yes eq) read = trans (cong Guard (atHit changed actor eq read))
      (cong (\c => not (provisionOverlap @{ke} claim (componentProvisions c)) && Guard rest)
        (trans same (cong fiberComponent (sym (justInjective (trans (sym (observed changed actor eq read)) occupied))))))
      where
        0 observed : (a, b : name) -> (equal : a = b) -> (0 read : decEq @{ne} a b = Yes equal) ->
          lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} a (Bind b row :: rest) = Just row
        observed a _ Refl exact = rewrite exact in Refl
    observe (No _) read = trans (cong Guard step)
      (cong (\remaining => not (provisionOverlap @{ke} claim (componentProvisions (fiberComponent row))) && remaining)
        (staticReplaceGuard ne ke claim changed old next rest (trans (sym observed) occupied) same))
      where
        0 observed : lookupEntries {key = name} {value = FiberAt name key value world error} @{ne}
          changed (Bind actor row :: rest) = lookupEntries {key = name} {value = FiberAt name key value world error} @{ne} changed rest
        observed = rewrite read in Refl

        0 step : replaceEntries {key = name} {value = FiberAt name key value world error} @{ne} changed next (Bind actor row :: rest) =
          Bind actor row :: replaceEntries @{ne} changed next rest
        step = rewrite read in Refl
