module DGamma.CP5L3R11PlainLiveAdvance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Decidable.Equality

%default total
%unbound_implicits off

||| The live projection ignores activation and discard accounting on an
||| ordinary edge. It uses precisely the native generation-environment update.
public export
0 l3r11PlainLiveAdvance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (ordinal : Nat) ->
  (action : Action name key value world error) -> (index : RegistrationIndexState name) ->
  indexedLiveGenerations (advanceRegistrationIndex @{nameEq} ordinal action index) =
  advanceGenerationEnvironment @{nameEq} ordinal action (indexedLiveGenerations index)
l3r11PlainLiveAdvance _ _ (OInsert _ Root _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance _ _ (OInsert _ (ChildOf _) _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance _ _ (ORetire _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance _ _ (ORemove _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance {name} {key} {world} {error} {value} nameEq ordinal (LBegin parent) index@(MkRegistrationIndexState live _ _ _) =
  observed (lookupCurrentGeneration @{nameEq} parent live) Refl
  where
    0 observed : (atParent : Maybe (RegistrationGeneration name)) ->
      (0 readback : lookupCurrentGeneration @{nameEq} parent live = atParent) ->
      indexedLiveGenerations (advanceRegistrationIndex @{nameEq} ordinal
        (the (Action name key value world error) (LBegin parent)) index) = live
    observed Nothing readback = rewrite readback in Refl
    observed (Just _) readback = rewrite readback in Refl
l3r11PlainLiveAdvance _ _ (LAdvance _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance _ _ (LDivert _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance _ _ (LLeave _) (MkRegistrationIndexState _ _ _ _) = Refl
l3r11PlainLiveAdvance _ _ (LUnload _) (MkRegistrationIndexState _ _ _ _) = Refl
