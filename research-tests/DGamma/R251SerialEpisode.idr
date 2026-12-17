module DGamma.R251SerialEpisode

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Locally installed native episode. Opening and body edges are kept at
||| their original states; no projected window or reconstructed action word.
public export
record R251SerialEpisode
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (actor : name)
  (before : SystemState name key value world error) where
  constructor R251Episode
  episodeOpenState : SystemState name key value world error
  episodeEndState : SystemState name key value world error
  episodeBegin : BeginStep nameEq keyEq actor before episodeOpenState
  episodeBody : Transitions episodeOpenState episodeEndState
  0 episodeInstalled : InstalledTrace name key world error value nameEq keyEq actor episodeBody
  0 episodeOwned : ActorLifecycleOnly nameEq actor episodeBody
