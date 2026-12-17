module DGamma.CP5NativeReductionPruning

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5L3R1InertEndpoint
import DGamma.CP5VestigialPruning
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

0 withdrawalAbsent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {eq : DecEq name} -> {actor : name} -> {source, target : SystemState name key value world error} ->
  WithdrawnNameResult eq actor source target ->
  fiberAt {name} {key} {world} {error} {value} eq (registry target) actor = Nothing
withdrawalAbsent (VestigialNameWithdrawn _ _ _ _ _ absent) = absent
withdrawalAbsent (NameAlreadyAbsent _ absent) = absent

0 reductionRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> RegistrationProtocol key value world error ->
  SystemState name key value world error -> name -> Nat
reductionRank {name} {key} {world} {error} {value} eq protocol source actor =
  maybe Z (maybe Z id . registrationRank protocol . fiberComponent)
    (fiberAt {name} {key} {world} {error} {value} eq (registry source) actor)

0 exactReductionRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (source : SystemState name key value world error) -> (actor : name) -> (cell : Fiber name key value world error) ->
  fiberAt {name} {key} {world} {error} {value} eq (registry source) actor = Just cell ->
  (rank : Nat) -> registrationRank protocol (fiberComponent cell) = Just rank -> reductionRank eq protocol source actor = rank
exactReductionRank eq protocol source actor cell found rank ranked = rewrite found in rewrite ranked in Refl

0 reductionChildRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (source : SystemState name key value world error) -> RegistryParentRanksIncrease protocol eq source ->
  (actor, child : name) -> (parent, cell : Fiber name key value world error) ->
  fiberAt {name} {key} {world} {error} {value} eq (registry source) actor = Just parent ->
  fiberAt {name} {key} {world} {error} {value} eq (registry source) child = Just cell ->
  fiberParent cell = ChildOf actor -> LT (reductionRank eq protocol source actor) (reductionRank eq protocol source child)
reductionChildRank eq protocol source ordered actor child parent cell atParent atChild owns =
  case ordered actor child cell atChild owns of
    MkParentRankWitness actual found parentRank childRank parentRanked childRanked lower =>
      rewrite exactReductionRank eq protocol source actor actual found parentRank parentRanked in
      rewrite exactReductionRank eq protocol source child cell atChild childRank childRanked in lower

0 dormantShape : {name, key, world, error : Type} -> {value : key -> Type} ->
  (cell : Fiber name key value world error) -> retired cell = True ->
  fiberLifecycle cell = Inactive Nothing -> bindings (ownedValues (fiberTable cell)) = [] -> DormantForPruning cell
dormantShape (MkFiber component parent True table (Inactive Nothing)) Refl Refl empty = Dormant component parent table empty

0 withdrawalDormant : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (source, target : SystemState name key value world error) -> noFailedFibers source = True ->
  (actor : name) -> WithdrawnNameResult eq actor source target ->
  (cell : Fiber name key value world error) -> fiberAt {name} {key} {world} {error} {value} eq (registry source) actor = Just cell ->
  DormantForPruning cell
withdrawalDormant eq source target healthy actor (NameAlreadyAbsent absent _) cell found = absurd (trans (sym found) absent)
withdrawalDormant eq source target healthy actor (VestigialNameWithdrawn original origFound retired uninstalled empty _) cell found =
  replace {p = DormantForPruning} (justInjective (trans (sym origFound) found))
    (dormantShape original retired (l3r1WithdrawnFiberCleanInactive eq source healthy actor original origFound uninstalled) empty)

0 controlledParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  {a, b : Fiber name key value world error} -> FiberControlRelated a b -> fiberParent a = fiberParent b
controlledParent (FibersControlRelated _ _ _ _ _ _ _ _ same _ _) = same

0 keptChildNeedsParent : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  (target : SystemState name key value world error) -> RegistryParentRanksIncrease protocol eq target ->
  (actor, child : name) -> (cell : Fiber name key value world error) -> fiberParent cell = ChildOf actor ->
  FiberControlMaybeRelated (Just cell) (fiberAt {name} {key} {world} {error} {value} eq (registry target) child) ->
  Not (fiberAt {name} {key} {world} {error} {value} eq (registry target) actor = Nothing)
keptChildNeedsParent {name} {key} {world} {error} {value} eq protocol target ordered actor child cell owns related absent =
  inspect (fiberAt {name} {key} {world} {error} {value} eq (registry target) child) Refl related
  where
    0 inspect : (seen : Maybe (Fiber name key value world error)) ->
      fiberAt {name} {key} {world} {error} {value} eq (registry target) child = seen ->
      FiberControlMaybeRelated (Just cell) seen -> Void
    inspect (Just peer) found (SomeControlFibers same) =
      absurd (trans (sym (parentFound (ordered actor child peer found (trans (sym (controlledParent same)) owns)))) absent)

||| The reduction's exact endpoint frame is downward closed: a surviving
||| child's unchanged parent pointer cannot name a withdrawn parent. The
||| rank witness at the reduced cut includes actual lookup of that parent.
0 withdrawalRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (source, target : SystemState name key value world error) ->
  noFailedFibers source = True -> RegistryParentRanksIncrease protocol eq source -> RegistryParentRanksIncrease protocol eq target ->
  (endpoint : CanonicalEndpointRelation name key world error value eq keyEq source target) ->
  PruningRoster name key world error value eq (reductionRank eq protocol source) (endpointWithdrawnNames endpoint) (registry source)
withdrawalRoster {name} {key} {world} {error} {value} eq keyEq protocol source target healthy sourceOrder targetOrder endpoint =
  MkPruningRoster (\actor, member => withdrawalDormant eq source target healthy actor (endpointNamesWithdrawn endpoint actor member))
    childSelected (reductionChildRank eq protocol source sourceOrder)
  where
    0 childSelected : (actor : name) -> Elem actor (endpointWithdrawnNames endpoint) ->
      (child : name) -> (cell : Fiber name key value world error) ->
      fiberAt {name} {key} {world} {error} {value} eq (registry source) child = Just cell ->
      fiberParent cell = ChildOf actor -> Elem child (endpointWithdrawnNames endpoint)
    childSelected actor parentSelected child cell found owns = case isElem @{eq} child (endpointWithdrawnNames endpoint) of
      Yes member => member
      No kept => absurd (keptChildNeedsParent eq protocol target targetOrder actor child cell owns
        (rewrite sym found in endpointControlsOutside endpoint child kept)
        (withdrawalAbsent (endpointNamesWithdrawn endpoint actor parentSelected)))

||| The control endpoint is the actual original registry after only the
||| reduction's current omissions. Thm 73(1), line 2302, qualifies the
||| endpoint this way; the ambient component is still the original one.
public export
record NativeReductionPruning
  (name, key, world, error : Type) (value : key -> Type) (nameEq : DecEq name) (keyEq : DecEq key)
  (original, reduced : SystemState name key value world error)
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original reduced) where
  constructor MkNativeReductionPruning
  reductionPruned : PrunedRegistry name key world error value nameEq
    (endpointWithdrawnNames endpoint) (endpointWithdrawnNames endpoint) (registry original)
  0 reductionPrunedControls : (actor : name) -> FiberControlMaybeRelated {name} {key} {world} {error} {value}
    (fiberAt {name} {key} {world} {error} {value} nameEq (prunedRegistry reductionPruned) actor)
    (fiberAt {name} {key} {world} {error} {value} nameEq (registry reduced) actor)

0 reductionPruningFrame : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {original, reduced : SystemState name key value world error} ->
  (endpoint : CanonicalEndpointRelation name key world error value nameEq keyEq original reduced) ->
  (done : PrunedRegistry name key world error value nameEq (endpointWithdrawnNames endpoint)
    (endpointWithdrawnNames endpoint) (registry original)) ->
  (actor : name) -> FiberControlMaybeRelated {name} {key} {world} {error} {value}
    (fiberAt {name} {key} {world} {error} {value} nameEq (prunedRegistry done) actor)
    (fiberAt {name} {key} {world} {error} {value} nameEq (registry reduced) actor)
reductionPruningFrame {nameEq} endpoint done actor = case isElem @{nameEq} actor (endpointWithdrawnNames endpoint) of
  Yes deleted => rewrite prunedMissing done actor deleted in
    rewrite withdrawalAbsent (endpointNamesWithdrawn endpoint actor deleted) in NoControlFibers
  No kept => rewrite pruningLookupOutside (pruningSteps done) actor kept in endpointControlsOutside endpoint actor kept

||| Lemma 57 pruning witnesses the actual reduction endpoint's control
||| frame. No canonical schedule, retiming or input match is needed.
export
0 nativeReductionPruning : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalState : SystemState name key value world error} -> (trace : Transitions initial finalState) ->
  (premises : CanonicalizationPremises name key world error value protocol nameEq keyEq trace) ->
  (reduction : ClosingFreeReduction name key world error value protocol nameEq keyEq trace) ->
  NativeReductionPruning name key world error value nameEq keyEq finalState (reducedFinal reduction) (cumulativeEndpoint reduction)
nativeReductionPruning {name} {key} {world} {error} {value} nameEq keyEq protocol {finalState} trace premises reduction =
  finish (pruneVestigial (reductionRank nameEq protocol finalState)
    (endpointWithdrawnNames (cumulativeEndpoint reduction)) (registry finalState)
    (withdrawalRoster nameEq keyEq protocol finalState (reducedFinal reduction)
      (replayNoFailure (chainReplayCapital premises)) (replayParentRanksIncrease (chainReplayCapital premises))
      (replayParentRanksIncrease (chainReplayCapital (reducedPremises reduction))) (cumulativeEndpoint reduction)))
  where
    0 finish : (done : PrunedRegistry name key world error value nameEq
        (endpointWithdrawnNames (cumulativeEndpoint reduction)) (endpointWithdrawnNames (cumulativeEndpoint reduction)) (registry finalState)) ->
      NativeReductionPruning name key world error value nameEq keyEq finalState (reducedFinal reduction) (cumulativeEndpoint reduction)
    finish done = MkNativeReductionPruning done (reductionPruningFrame (cumulativeEndpoint reduction) done)
