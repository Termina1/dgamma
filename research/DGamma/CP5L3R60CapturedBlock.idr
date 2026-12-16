module DGamma.CP5L3R60CapturedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60Forward
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

parameters {name, key, world, error : Type} {value : key -> Type}
           (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
           {first, last : SystemState name key value world error} (whole : Transitions first last)
           (openingOrdinal : Nat) (component : Component key value world error)
           (terminal : SystemState name key value world error)
  ||| A certificate for *one* episode block, not a result of scanning a tape.
  ||| Its callbacks/accumulator pushes are literal native captures. Between
  ||| them the certificate supplies defined foreign-only paths in this same
  ||| original tape. A path supplies neither the isolated run nor its recovery.
  public export
  data L3R60CapturedBlock :
    SystemState name key value world error ->
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
    List (L3R60Forward whole) -> Type where
    L3R60CapturedDone :
      {cut : SystemState name key value world error} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut) (projectEffectState @{nameEq} terminal) ->
      L3R60CapturedBlock cut undo undo []
    L3R60CapturedStep :
      {cut : SystemState name key value world error} ->
      {view : View name (dependencies (componentDependencies component))} ->
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {letters : List (L3R60Forward whole)} ->
      (yielded : L3R48LocatedYield nameEq keyEq actor whole component view step rest) ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence (atYieldOccurrence yielded))) ->
      (0 sameEpisode : locatedActionOrdinal (episodeBegin stamp) = openingOrdinal) ->
      L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut)
        (projectEffectState @{nameEq} (actionBeforeState (atYieldOccurrence yielded))) ->
      L3R60CapturedBlock (actionAfterState (atYieldOccurrence yielded))
        (pushLocalUndo @{keyEq} (componentProvisions component) (atYieldPriorUndo yielded)
          (stageInverse (nativeEvaluation (atYieldNative yielded)))) endUndo letters ->
      L3R60CapturedBlock cut (atYieldPriorUndo yielded) endUndo
        (MkL3R60Forward nameEq keyEq actor component view step rest yielded stamp :: letters)
