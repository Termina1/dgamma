module DGamma.CP5L3R61Forward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R60EpisodeOrigin
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a successful physical iterator head is a retained letter.
||| This includes a real nonempty Advance landing in Unloading.
||| No Table-1 frame, empty Finish, reachable-but-unexecuted suffix or
||| Unload can inhabit this alphabet.
public export
record L3R61Forward
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (whole : Transitions first last) where
  constructor MkL3R61Forward
  forwardNameEq : DecEq name
  forwardKeyEq : DecEq key
  forwardActor : name
  0 forwardComponent : Component key value world error
  0 forwardView : View name (dependencies (componentDependencies forwardComponent))
  0 forwardStep : StepEffect key value world error (dependencies (componentDependencies forwardComponent)) (componentProvisions forwardComponent)
  0 forwardRest : List (StepEffect key value world error (dependencies (componentDependencies forwardComponent)) (componentProvisions forwardComponent))
  0 forwardOccurrence : LocatedActionOccurrence (LAdvance forwardActor) whole
  0 forwardPriorUndo : LocalState key value world (componentProvisions forwardComponent) -> LocalState key value world (componentProvisions forwardComponent)
  0 forwardCapture : L3R61Capture forwardNameEq forwardKeyEq forwardActor forwardOccurrence forwardComponent
    forwardView forwardStep forwardRest forwardPriorUndo
  0 forwardEpisode : L3R60EpisodeOrigin forwardNameEq forwardKeyEq forwardActor whole (beforeActionOccurrence forwardOccurrence)
