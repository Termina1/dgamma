module DGamma.R247InspectInlineAttachedOwner

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R247InspectLocatedBlock
import DGamma.R247InspectOneRootBundle
import DGamma.R247InspectOwnerCore
import Decidable.Equality

%default total
%unbound_implicits off

||| Restricted complete attached body when core, root and controls really
||| are consecutive. The caller supplies only the native cut, root label
||| and alignment. The checker derives the core grammar, shared-key reason,
||| root roster/controls, installation and exterior lifecycle evidence.
||| Not a producer of a swap or a wrapper around a split owner triplet.
public export
0 r247InspectInlineAttachedOwner :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner, root : name) ->
  (component : Component key value world error) ->
  {initial, pre, opened, cut, born, attachEnd, end : SystemState name key value world error} ->
  {global : Transitions initial end} ->
  (earlier : Transitions initial pre) -> (opening : BeginStep nameEq keyEq owner pre opened) ->
  (core : Transitions opened cut) -> (birth : Transition cut born) -> (controls : Transitions born attachEnd) ->
  (later : Transitions attachEnd end) -> transitionAction birth = OInsert root Root component ->
  appendTransitions earlier (MoreTransitions (beginTransition opening)
    (appendTransitions (appendTransitions core (MoreTransitions birth controls)) later)) = global ->
  AlignedTransitions name key world error value nameEq keyEq (appendTransitions core (MoreTransitions birth controls)) ->
  Maybe (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner global)
r247InspectInlineAttachedOwner nameEq keyEq owner root component earlier opening core birth controls later label exact aligned =
  case r247InspectOwnerCore nameEq owner core of
    Nothing => Nothing
    Just owned => case r247InspectOneRootBundle nameEq keyEq owner root component core birth controls label of
      Nothing => Nothing
      Just (_, ordered) => r247InspectLocatedBlock nameEq keyEq owner earlier opening
        (appendTransitions core (MoreTransitions birth controls)) later exact aligned
        (ActorWithForcedRoots core owned (MoreTransitions birth controls) ordered)
