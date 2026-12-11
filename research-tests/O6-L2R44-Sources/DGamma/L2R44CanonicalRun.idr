module DGamma.L2R44CanonicalRun

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import Data.List.Quantifiers
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Distinct
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R44SourceChoice

%default total
%unbound_implicits off

||| One concrete presentation with the original physical ready roster.
||| No anchor, output itinerary, normal result or reached cut is an input.
public export
record ReadyReleaseSource {key, world, error : Type} {value : key -> Type}
  (ne : DecEq Nat) (ke : DecEq key) (owner, seed : Nat)
  (comp : Component key value world error)
  {ambient : world} {source : Registry Nat key value world error}
  {roots : List (Nat, Component key value world error)}
  {initial : SystemState Nat key value world error}
  (stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source))
  (before : List Nat) (oldEnd : SystemState Nat key value world error) where
  constructor MkReadyReleaseSource
  sourceRoute : ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source before ((seed, comp) :: roots) oldEnd
  sourceRoster : LeafRoster {name = Nat} {key} {world} {error} {value} ne owner source before
  0 sourceValid : registryWellFormed {name = Nat} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True
  0 noEarlierRemove : All (\action => nonRemoveLabel action = True) (chainWord (ownerRosterTape stem))

||| The solver's erased native result is the actual R42 result at its
||| existentially selected actor. Its original path is still an index.
public export
0 CanonicalReleaseReturn : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) -> Type
CanonicalReleaseReturn {key} {world} {error} {value} {ne} {ke} {owner} {seed} {comp}
    {ambient} {source} {roots} {initial} {before} {oldEnd} {stem} input =
  DPair Nat (\actor => AnchoredNativeRelease {key} {world} {error} {value} ne ke owner actor seed comp
    {ambient} {source} {before} {roots} {initial} {oldEnd} (ownerRosterTape stem) (sourceRoute input))

||| Interpret the anchor actually selected from the source. R42's exact
||| Maybe-success theorem lets us take the value of the genuine producer.
public export
0 interpretCanonicalChoice : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  ReleaseAnchorChoice ne source comp before -> CanonicalReleaseReturn input
interpretCanonicalChoice {ne} {ke} {owner} {seed} {comp} {ambient} {source} {stem} input
    (Element (actor ** hit) present) =
  (actor ** fromJust
    (normalizeAnchoredRelease ne ke owner actor seed comp ambient source stem
      (sourceRoute input) (sourceRoster input) (sourceValid input) (noEarlierRemove input))
    @{supportedNormalizerReturns ne ke owner actor seed comp ambient source stem
      (sourceRoute input) (sourceRoster input) (sourceValid input) (noEarlierRemove input)
      present (sourceFiber hit) (lookupFound hit) (sharedKey hit) (provisionOfActor hit) (provisionOfRoot hit)})

||| No supported sibling means no call to the native producer. Otherwise
||| the checked interpreted path is returned, not a separately built route.
public export
0 normalizeCanonicalRelease : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) -> Maybe (CanonicalReleaseReturn input)
normalizeCanonicalRelease {ne} {ke} {comp} {source} {before} input =
  map (interpretCanonicalChoice input) (chooseReleaseAnchor ne ke source comp before)

||| Capture the exact native value returned on the observed source choice.
||| The result's actor is the one read by the source algorithm.
export
0 canonicalOnObservedChoice : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (selected : ReleaseAnchorChoice ne source comp before) ->
  (0 observed : chooseReleaseAnchor ne ke source comp before = Just selected) ->
  (returned : CanonicalReleaseReturn input **
    (normalizeCanonicalRelease input = Just returned, fst returned = fst (Subset.fst selected)))
canonicalOnObservedChoice input selected@(Element (actor ** hit) present) observed =
  (interpretCanonicalChoice input selected ** (rewrite observed in Refl, Refl))

||| Genuine success starts from existence of one source overlap and real
||| original readiness. The witness need not be the chosen actor or key.
export
0 canonicalCallReturns : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (actor : Nat) -> (0 present : Elem actor before) -> (0 overlap : SourceOverlap ne source comp actor) ->
  (selected : ReleaseAnchorChoice ne source comp before ** returned : CanonicalReleaseReturn input **
    (chooseReleaseAnchor ne ke source comp before = Just selected,
     normalizeCanonicalRelease input = Just returned, fst returned = fst (Subset.fst selected)))
canonicalCallReturns {ne} {ke} {source} {comp} {before} input actor present overlap =
  case observeReleaseValue (chooseReleaseAnchor ne ke source comp before) of
    (Nothing ** none) => void (noSourceOverlapOnFailure ne ke source comp before none actor present overlap)
    (Just hit ** observed) => case canonicalOnObservedChoice input hit observed of
      (result ** (called, chosen)) => (hit ** result ** (observed, called, chosen))

||| Read the operational result's word, independently of its proof term.
public export
0 canonicalWord : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) -> CanonicalReleaseReturn input -> List Nat
canonicalWord {key} {world} {error} {value} {ne} {ke} {seed} {comp} {ambient} {source} {roots} input (actor ** result) =
  wordOf (reorderedRoute (nativeReturn result))
  where
    0 wordOf : {word : List Nat} -> {end : SystemState Nat key value world error} ->
      ReleaseRoute {name = Nat} {key} {world} {error} {value} ne ke ambient source word ((seed, comp) :: roots) end -> List Nat
    wordOf {word} _ = word

||| The actual final state used as the full trace's dependent endpoint.
public export
0 canonicalDestination : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) -> CanonicalReleaseReturn input -> SystemState Nat key value world error
canonicalDestination input (actor ** result) = destination (nativeReturn result)

||| The returned release interpretation appended to the actual quiet stem.
public export
0 canonicalWhole : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (result : CanonicalReleaseReturn input) -> Transitions initial (canonicalDestination input result)
canonicalWhole {stem} input (actor ** result) =
  appendTransitions (ownerRosterTape stem) (releaseRouteTrace (reorderedRoute (nativeReturn result)))

||| The release cut, every ordered root handover and the terminal point.
public export
0 canonicalSnapshots : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) -> CanonicalReleaseReturn input -> List (RuntimeSnapshot Nat key world error value)
canonicalSnapshots input (actor ** result) = rootSuffixSnapshots (releaseRootSuffix (reorderedRoute (nativeReturn result)))
