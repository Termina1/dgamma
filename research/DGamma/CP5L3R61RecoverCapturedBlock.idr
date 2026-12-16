module DGamma.CP5L3R61RecoverCapturedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5L3R51DefinedAgainstJust
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R60EmptyAccumulatorRecovery
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60EpisodeStartPath
import DGamma.CP5L3R61FoldCapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Run
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R60UnloadTransformation
import DGamma.CP5L3R60UnloadUsesAccumulator
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Derive identity up to relatedness for the isolated captured word followed
||| by its actual Unload. Inputs are exact native captures/foreign spans and
||| the literal terminal accumulator read, *not* an isolated identity or run.
||| The selected block can end in a nonempty captured landing.
public export
0 l3r61RecoverCapturedBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (closing : L3R60Unload whole) -> {letters : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} -> {outcome : Maybe error} ->
  (0 empty : bindings (registry first) = []) ->
  AlignedTransitions name key world error value (unloadNameEq closing) (unloadKeyEq closing) whole ->
  TraceIndependent name key world error value (unloadKeyEq closing) whole ->
  L3R61CapturedBlock (unloadNameEq closing) (unloadKeyEq closing) (unloadActor closing) whole
    (locatedActionOrdinal (episodeBegin (unloadEpisode closing))) component (actionBeforeState (unloadAt closing))
    (actionAfterState (episodeBegin (unloadEpisode closing))) (\input => input) undo letters ->
  (0 found : lookupFiber @{unloadNameEq closing} (unloadActor closing) (registry (actionBeforeState (unloadAt closing))) =
    Just (MkFiber component parent bit table (Unloading undo view outcome))) ->
  (image : EffectState name key value world ** restored : EffectState name key value world **
    (L3R61Run whole letters (projectEffectState @{unloadNameEq closing} first) image,
     runTraceEffectTransformation (l3r60UnloadTransformation closing) image = Just restored,
     EffectStateRelated (unloadKeyEq closing) restored (projectEffectState @{unloadNameEq closing} first)))
l3r61RecoverCapturedBlock {first} closing {component} empty aligned independent captured found =
  case l3r51DefinedAgainstJust (l3r60EmptyAccumulatorRecovery (unloadNameEq closing) (unloadKeyEq closing)
      (unloadActor closing) (componentProvisions component) first empty) of
    (startImage ** (startRan, startRelated)) =>
      case l3r61FoldCapturedBlock independent captured (projectEffectState @{unloadNameEq closing} first)
          (l3r60EpisodeStartPath (unloadEpisode closing) empty aligned independent) startRan of
        (image ** restored ** (word, _, finalRan, finalRelated)) =>
          (image ** restored ** (word, trans (l3r60UnloadUsesAccumulator closing found image) finalRan,
            transitive (EffectStateEquivalence (unloadKeyEq closing)) finalRelated startRelated))
