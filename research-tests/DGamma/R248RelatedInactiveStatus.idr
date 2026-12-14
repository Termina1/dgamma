module DGamma.R248RelatedInactiveStatus

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Data.Maybe
import DGamma.CP3

%default total
%unbound_implicits off

||| Full renamed controls preserve the actual lifecycle constructor's
||| inactivity observation, including the absent-versus-present distinction.
public export
0 r248RelatedInactiveStatus :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {renaming : NameBijection name} -> {left, right : Maybe (Fiber name key value world error)} ->
  MaybeFiberRelatedBy renaming left right ->
  map (\row => isInactive (fiberLifecycle row)) left = map (\row => isInactive (fiberLifecycle row)) right
r248RelatedInactiveStatus RenamedAbsent = Refl
r248RelatedInactiveStatus {name} {key} {world} {error} {value} (RenamedPresent (RenamedFibers _ _ _ _ _ _ leftLife rightLife _ _ related)) =
  cong Just (samePhase leftLife rightLife related)
  where
    0 samePhase : {deps : List key} -> {provision : CoeffectSpec key} ->
      (leftLife, rightLife : Lifecycle key value world error name deps provision) ->
      LifecycleRelatedBy renaming leftLife rightLife -> isInactive leftLife = isInactive rightLife
    samePhase _ _ (RenamedInactive _) = Refl
    samePhase _ _ (RenamedReloading _ _ _) = Refl
    samePhase _ _ (RenamedActive _ _) = Refl
    samePhase _ _ (RenamedUnloading _ _ _) = Refl
