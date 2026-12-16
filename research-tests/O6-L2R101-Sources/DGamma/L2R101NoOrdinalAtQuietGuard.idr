module DGamma.L2R101NoOrdinalAtQuietGuard

import Data.List
import Data.List.Elem
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R10ReleaseAgreement

%default total
%unbound_implicits off

||| The native bounded guard being false makes the same action emit no
||| relative ordinal. Observe the actual fiber and overlap decisions.
export
0 noOrdinalAtQuietGuard : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (seed : Component key value world error) ->
  (source : SystemState name key value world error) -> (action : Action name key value world error) ->
  (0 quiet : ownChildReleaseStep ne ke seed source action = False) -> ordinalAtAction ne ke seed source action = []
noOrdinalAtQuietGuard ne ke seed source (OInsert _ _ _) quiet = Refl
noOrdinalAtQuietGuard ne ke seed source (ORetire _) quiet = Refl
noOrdinalAtQuietGuard ne ke seed source (LBegin _) quiet = Refl
noOrdinalAtQuietGuard ne ke seed source (LAdvance _) quiet = Refl
noOrdinalAtQuietGuard ne ke seed source (LDivert _) quiet = Refl
noOrdinalAtQuietGuard ne ke seed source (LLeave _) quiet = Refl
noOrdinalAtQuietGuard ne ke seed source (LUnload _) quiet = Refl
noOrdinalAtQuietGuard {name} {key} {world} {error} {value} ne ke seed source (ORemove child) quiet =
  readRow (lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry source)) Refl quiet
  where
    0 agree : (right, left : List key) -> (start : Bool) ->
      foldl (\yes, item => yes || isYes (isElem @{ke} item right)) start left =
      foldl (\yes, item => yes || elemDec @{ke} item right) start left
    agree right [] start = Refl
    agree right (item :: rest) start = rewrite releaseScanAgrees ke item right in agree right rest (start || elemDec @{ke} item right)

    0 noHit : (left, right : List key) -> (0 silent : any (\item => elemDec @{ke} item right) left = False) ->
      overlapOrdinals ke left right (any (\item => isYes (isElem @{ke} item right)) left) Refl = []
    noHit left right silent = observe (any (\item => isYes (isElem @{ke} item right)) left) Refl
      (trans (agree right left False) silent)
      where
        0 observe : (seen : Bool) -> (0 exact : any (\item => isYes (isElem @{ke} item right)) left = seen) ->
          (0 absent : any (\item => isYes (isElem @{ke} item right)) left = False) -> overlapOrdinals ke left right seen exact = []
        observe False exact absent = Refl
        observe True exact absent = absurd (trans (sym exact) absent)

    0 readParent : (fiber : Fiber name key value world error) -> (parent : Parent name) ->
      (0 exact : fiberParent fiber = parent) ->
      (0 silent : childDeclaredOverlap ke seed parent (fiberComponent fiber) = False) -> ordinalAtParent ke seed fiber parent exact = []
    readParent fiber Root exact silent = Refl
    readParent fiber (ChildOf _) exact silent = noHit
      (dependencies (componentProvisions (fiberComponent fiber))) (dependencies (componentProvisions seed)) silent

    0 readRow : (seen : Maybe (Fiber name key value world error)) ->
      (0 exact : lookupFiber {name} {key} {world} {error} {value} @{ne} child (registry source) = seen) ->
      (0 silent : foundChildOverlap ke seed seen = False) -> ordinalAtLookup ne ke seed child source seen exact = []
    readRow Nothing exact silent = Refl
    readRow (Just fiber) exact silent = readParent fiber (fiberParent fiber) Refl silent
