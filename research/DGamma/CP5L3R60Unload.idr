module DGamma.CP5L3R60Unload

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A checked Unload is a transient closing operation, not a member of
||| the retained alphabet. Its evaluator freezes the physical source.
public export
record L3R60Unload
  {name, key, world, error : Type} {value : key -> Type}
  {first, last : SystemState name key value world error}
  (whole : Transitions first last) where
  constructor MkL3R60Unload
  unloadNameEq : DecEq name
  unloadKeyEq : DecEq key
  unloadActor : name
  0 unloadAt : LocatedActionOccurrence (LUnload unloadActor) whole
  0 unloadNative : UnloadStep unloadNameEq unloadKeyEq unloadActor (actionBeforeState unloadAt) (actionAfterState unloadAt)
  0 unloadEdge : locatedTransition unloadAt = unloadTransition unloadNative
  0 unloadEpisode : L3R60EpisodeOrigin unloadNameEq unloadKeyEq unloadActor whole (beforeActionOccurrence unloadAt)
