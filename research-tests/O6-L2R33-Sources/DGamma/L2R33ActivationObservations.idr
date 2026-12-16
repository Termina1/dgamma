module DGamma.L2R33ActivationObservations

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R33ActivationFixture
import DGamma.L2R33ActivationReplay
import Data.DPair
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

import DGamma.L2R29Occupancy

import Data.List.Elem

import Data.List.Quantifiers

import DGamma.L2R33OriginalOrder

%default total
%unbound_implicits off

||| Compute both predicates on the genuine final original activation cut.
export
0 originalActivationQuiet :
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (activationCut 4) = True,
   noFailedFibers (activationCut 4) = True)
originalActivationQuiet = (Refl, Refl)

||| Compute the same observations on the actual reached snapshot's complete
||| ordered binding list, abstracting its own erased uniqueness proof only.
export
0 reachedActivationQuiet : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 actual : runtimeSnapshot end = runtimeSnapshot (activationCut 4)) ->
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True, noFailedFibers end = True)
reachedActivationQuiet (MkSystemState ambient (MkCoeffectContext entries unique)) actual =
  replace {p = terminalAt} (sym (cong snapshotBindings actual)) (\ownUnique => (Refl, Refl)) unique
  where
    0 terminalAt : (entries : List (Binding Nat (FiberAt Nat Bool (\key => Unit) Unit String))) -> Type
    terminalAt entries = (0 ownUnique : UniqueKeys (bindingKeys entries)) ->
      (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (MkSystemState ambient (MkCoeffectContext entries ownUnique)) = True,
       noFailedFibers (MkSystemState ambient (MkCoeffectContext entries ownUnique)) = True)

||| Inspect every actually found cell after the two original activations.
||| Both leaves retain Root and empty dependencies; neither child returns.
export
0 activatedOriginalLookupFacts : (n : Nat) -> (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} n (registry (activationCut 4)) = Just fiber) ->
  (fiberParent fiber = Root, dependencies (componentDependencies (fiberComponent fiber)) = [])
activatedOriginalLookupFacts n fiber found = choose _ allFacts
  (lookupFiberInRegistryEntries (fst fixtureDictionaries) (registry (activationCut 4)) n fiber found)
  where
    property : Binding Nat (FiberAt Nat Bool (\key => Unit) Unit String) -> Type
    property (Bind _ f) = (fiberParent f = Root, dependencies (componentDependencies (fiberComponent f)) = [])
    0 allFacts : All property (registryFibers {name = Nat} {key = Bool} {value = \k => Unit} {world = Unit} {error = String}
      (registry (activationCut 4)))
    allFacts = (Refl, Refl) :: (Refl, Refl) :: (Refl, Refl) :: []
    0 choose : (entries : List (Binding Nat (FiberAt Nat Bool (\key => Unit) Unit String))) ->
      (0 ok : All property entries) -> Elem (Bind n fiber) entries ->
      (fiberParent fiber = Root, dependencies (componentDependencies (fiberComponent fiber)) = [])
    choose [] [] present = absurd present
    choose (_ :: rest) (here :: later) Here = here
    choose (_ :: rest) (_ :: later) (There present) = choose rest later present

||| The least support is recomputed at the real extended original endpoint.
||| Its support *set* still agrees, and support edges are separately excluded.
export
0 activatedOriginalLinearizes : LinearizesSupport Nat Bool Unit String (\k => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (activationCut 4) [0,4,5]
activatedOriginalLinearizes = MkLinearizesSupport (orderUnique registeredLinearizes)
  (\n, present => replace {p = \xs => listMember @{fst fixtureDictionaries} n xs = True} sameSupport
    (orderSound registeredLinearizes n present))
  (\n, supported => orderComplete registeredLinearizes n (replace
    {p = \xs => listMember @{fst fixtureDictionaries} n xs = True} (sym sameSupport) supported))
  (\lo, hi, path, _, _ => void (noPath path))
  where
    0 sameSupport : supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (registeredState 12) =
      supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (activationCut 4)
    sameSupport = Refl
    0 noEdge : {from, to : Nat} -> SupportEdge (fst fixtureDictionaries) (activationCut 4) from to -> Void
    noEdge {to} (SupportPrecedence edge) = absurd (replace {p = Elem (edgeKey edge)}
      (snd (activatedOriginalLookupFacts to (consumerFiber edge) (consumerFound edge))) (consumerDeclares edge))
    noEdge {to} (SupportParent edge) = case
      trans (sym (fst (activatedOriginalLookupFacts to (childFiber edge) (childFound edge)))) (childParent edge) of
      Refl impossible
    0 noPath : {from, to : Nat} -> SupportPath (fst fixtureDictionaries) (activationCut 4) from to -> Void
    noPath (SupportPathOne edge) = noEdge edge
    noPath (SupportPathMore edge _) = noEdge edge

||| Four separately checked observations on the actual original and replay
||| endpoints. The replay's final state is not an assumed future state.
export
0 bothActivatedQuiet : {0 source : SystemState Nat Bool (\key => Unit) Unit String} ->
  (replayed : LeafActivationReplay source) ->
  (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (activationCut 4) = True,
   noFailedFibers (activationCut 4) = True,
   quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (afterFinish5 (leafReplay replayed)) = True,
   noFailedFibers (afterFinish5 (leafReplay replayed)) = True)
bothActivatedQuiet replayed =
  (fst originalActivationQuiet, snd originalActivationQuiet,
   reachedActivationQuiet (afterFinish5 (leafReplay replayed)) (finish5Snapshot replayed))
