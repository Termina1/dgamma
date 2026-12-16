module DGamma.CP5L3R61CapturedBlock

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Forward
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
  ||| original tape. Landing must be the last captured letter; later
  ||| physical control/foreign edges need not be absent. Paths supply
  ||| neither the isolated run nor its recovery.
  public export
  data L3R61CapturedBlock :
    SystemState name key value world error ->
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
    (LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)) ->
    List (L3R61Forward whole) -> Type where
    L3R61CapturedDone :
      {cut : SystemState name key value world error} ->
      {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut) (projectEffectState @{nameEq} terminal) ->
      L3R61CapturedBlock cut undo undo []
    L3R61CapturedStep :
      {cut : SystemState name key value world error} ->
      {view : View name (dependencies (componentDependencies component))} ->
      {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
      {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
      {endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      {letters : List (L3R61Forward whole)} ->
      {priorUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
      (located : LocatedActionOccurrence (LAdvance actor) whole) ->
      (native : L3R61Capture nameEq keyEq actor located component view step rest priorUndo) ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
      (0 sameEpisode : locatedActionOrdinal (episodeBegin stamp) = openingOrdinal) ->
      (0 landingLast : l3r61Lands (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp) = True -> letters = []) ->
      L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} cut)
        (projectEffectState @{nameEq} (actionBeforeState located)) ->
      L3R61CapturedBlock (actionAfterState located)
        (pushLocalUndo @{keyEq} (componentProvisions component) priorUndo
          (snd (l3r61Evaluated (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp)))) endUndo letters ->
      L3R61CapturedBlock cut priorUndo endUndo
        (MkL3R61Forward nameEq keyEq actor component view step rest located priorUndo native stamp :: letters)
