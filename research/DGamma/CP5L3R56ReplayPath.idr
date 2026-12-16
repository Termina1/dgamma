module DGamma.CP5L3R56ReplayPath

import DGamma.Calculus
import DGamma.CP4RecoveryModelTrace
import DGamma.CP5L3R56ForeignPath
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the checked replay's own source and final effect states. An
||| embedded foreign occurrence is run at the replay state, not its
||| physical source projection; own occurrences are skipped as in replay.
public export
0 l3r56ReplayPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {keyEq : DecEq key} -> {actor : name} ->
  {first, last, start, end : SystemState name key value world error} ->
  {whole : Transitions first last} -> {segment : Transitions start end} ->
  {source, target : EffectState name key value world} ->
  (0 embedded : OccurrenceEmbedding segment whole) ->
  ForeignReplay name key world error value keyEq actor segment source target ->
  L3R56ForeignPath keyEq actor whole source target
l3r56ReplayPath embedded (ReplayDone related) = L3R56Bridge related L3R56Stay
l3r56ReplayPath {whole} embedded (ReplayOwn {rest} edge _ tail) =
  l3r56ReplayPath (tailOccurrenceEmbedding edge rest whole embedded) tail
l3r56ReplayPath {name} {key} {world} {error} {value} {actor} {whole} embedded
    (ReplayForeign {rest} (Fired {before} {afterState} edgeNameEq edgeKeyEq action tag checked) foreignActor runs tail) =
  L3R56Actual before afterState edgeNameEq edgeKeyEq action tag checked
    (embedded (Fired {before} {afterState} edgeNameEq edgeKeyEq action tag checked) OccursHere)
    (\same => foreignActor (trans (ownerOf action tag checked) (sym same))) runs
    (l3r56ReplayPath (tailOccurrenceEmbedding
      (Fired {before} {afterState} edgeNameEq edgeKeyEq action tag checked) rest whole embedded) tail)
  where
    0 ownerOf : (act : Action name key value world error) -> (rule : RuleTag) ->
      (eqn : checkedApplyAction @{edgeNameEq} @{edgeKeyEq} act before = Just (rule, afterState)) ->
      transitionActor (Fired {before} {afterState} edgeNameEq edgeKeyEq act rule eqn) = actionOwner act
    ownerOf (OInsert _ _ _) _ _ = Refl
    ownerOf (ORetire _) _ _ = Refl
    ownerOf (ORemove _) _ _ = Refl
    ownerOf (LBegin _) _ _ = Refl
    ownerOf (LAdvance _) _ _ = Refl
    ownerOf (LDivert _) _ _ = Refl
    ownerOf (LLeave _) _ _ = Refl
    ownerOf (LUnload _) _ _ = Refl
