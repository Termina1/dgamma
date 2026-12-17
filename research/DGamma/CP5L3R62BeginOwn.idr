module DGamma.CP5L3R62BeginOwn

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OpeningSeed
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ProgramInstalled
import DGamma.Metatheory
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Seed the opened actor at this exact Begin. The lookup is read from the
||| checked rule, not posited; it has the full program and identity undo.
public export
0 l3r62BeginOwn :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (physical : Transitions first before) -> {selected : List (L3R61Forward whole)} ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LBegin actor) before = Just (LBeginTag, afterState)) ->
  (0 remaining : Transitions afterState last) ->
  (0 split : appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag checked) remaining) = whole) ->
  L3R62ActorAt nameEq keyEq actor whole physical selected ->
  L3R62ActorAt nameEq keyEq actor whole
    (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag checked) NoTransitions)) selected
l3r62BeginOwn {name} nameEq keyEq actor {first} {before} {afterState} {last} {whole} physical checked remaining split
    (L3R62Off _ _ _ _ _ _) =
  case l3r48OpeningSeed nameEq keyEq actor before afterState (MkBeginStep checked) of
    (component ** parent ** table ** view ** (_, _, opened)) =>
      L3R62On nameEq keyEq actor whole _ opened (L3R62Reloading component [] [] Refl Refl []) stamp
        (L3R61CapturedDone nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component afterState L3R56Stay)
  where
    0 stamp : L3R60EpisodeOrigin nameEq keyEq actor whole
      (appendTransitions physical (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag checked) NoTransitions))
    stamp = MkL3R60EpisodeOrigin
      (MkLocatedActionOccurrence before afterState physical (Fired nameEq keyEq (LBegin actor) LBeginTag checked) remaining Refl split)
      (MkBeginStep checked) Refl NoTransitions (InstalledEnd (snd (snd (lBeginBoundary nameEq keyEq actor before afterState LBeginTag checked)))) Refl
l3r62BeginOwn nameEq keyEq actor {before} {afterState} physical checked remaining split
    (L3R62On _ _ _ _ _ {component} {parent} {bit} {table} {life} found program _ _) =
  absurd (trans (sym (trans (installedAtFound nameEq actor before (MkFiber component parent bit table life) found)
    (l3r62ProgramInstalled program))) (fst (snd (lBeginBoundary nameEq keyEq actor before afterState LBeginTag checked))))
