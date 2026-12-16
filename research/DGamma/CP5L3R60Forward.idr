module DGamma.CP5L3R60Forward

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48LocatedYield
import DGamma.CP5L3R60EpisodeOrigin
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a successful physical iterator head is a retained letter.
||| No Table-1 frame, empty Finish, reachable-but-unexecuted suffix or
||| Unload can inhabit this alphabet.
public export
record L3R60Forward
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (whole : Transitions first last) where
  constructor MkL3R60Forward
  forwardNameEq : DecEq name
  forwardKeyEq : DecEq key
  forwardActor : name
  0 forwardComponent : Component key value world error
  0 forwardView : View name (dependencies (componentDependencies forwardComponent))
  0 forwardStep : StepEffect key value world error (dependencies (componentDependencies forwardComponent)) (componentProvisions forwardComponent)
  0 forwardRest : List (StepEffect key value world error (dependencies (componentDependencies forwardComponent)) (componentProvisions forwardComponent))
  0 forwardYield : L3R48LocatedYield forwardNameEq forwardKeyEq forwardActor whole forwardComponent forwardView forwardStep forwardRest
  0 forwardEpisode : L3R60EpisodeOrigin forwardNameEq forwardKeyEq forwardActor whole (beforeActionOccurrence (atYieldOccurrence forwardYield))
