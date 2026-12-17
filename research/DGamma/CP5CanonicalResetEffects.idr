module DGamma.CP5CanonicalResetEffects

import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Core
import DGamma.Unified
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| An exact effect row after keeping all tables or clearing one actor's
||| table. This describes arbitrary effect origins, including nonempty
||| off-origin tables that no successful source execution reaches.
public export
resetRows : {name, key : Type} -> {value : key -> Type} ->
  DecEq name -> Bool -> name -> (name -> List (Binding key value)) -> name -> List (Binding key value)
resetRows _ False _ rows wanted = rows wanted
resetRows ne True actor rows wanted = case decEq @{ne} wanted actor of
  Yes _ => []
  No _ => rows wanted

public export
0 TracksReset : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> name -> Bool -> PartialEffectMap name key value Unit -> Type
TracksReset {name} {key} {value} ne actor cleared map = (input : EffectState name key value Unit) ->
  (output : EffectState name key value Unit ** (map input = Just output,
    (wanted : name) -> bindings (effectTables output wanted) =
      resetRows ne cleared actor (bindings . effectTables input) wanted))

private
0 readEmptyReset : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (table : CoeffectContext key value) -> bindings table = [] ->
  (state : EffectState name key value Unit) -> (wanted : name) ->
  bindings (effectTables (setEffectTable @{ne} actor table state) wanted) =
    resetRows ne True actor (bindings . effectTables state) wanted
readEmptyReset ne actor table empty state wanted with (decEq @{ne} wanted actor)
  readEmptyReset ne actor table empty state actor | Yes Refl = empty
  readEmptyReset ne actor table empty state wanted | No _ = Refl

export
0 emptyResetTracks : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> TracksReset {key} {value} ne actor True
    (\state => Just (setEffectTable @{ne} actor emptyContext state))
emptyResetTracks ne actor state = (_ ** (Refl, readEmptyReset ne actor emptyContext Refl state))

export
0 resetTracksObservation : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (map : PartialEffectMap name key value Unit) ->
  ((input : EffectState name key value Unit) ->
    (table : CoeffectContext key value ** (bindings table = [],
      map input = Just (setEffectTable @{ne} actor table input)))) -> TracksReset ne actor True map
resetTracksObservation ne actor map observe input = case observe input of
  (table ** (empty, run)) => (_ ** (run, readEmptyReset ne actor table empty input))

private
0 resetRespects : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cleared : Bool) -> (actor : name) ->
  (left, right : name -> List (Binding key value)) ->
  ((n : name) -> left n = right n) -> (wanted : name) ->
  resetRows ne cleared actor left wanted = resetRows ne cleared actor right wanted
resetRespects ne False actor left right rows wanted = rows wanted
resetRespects ne True actor left right rows wanted with (decEq @{ne} wanted actor)
  resetRespects ne True actor left right rows wanted | Yes _ = Refl
  resetRespects ne True actor left right rows wanted | No _ = rows wanted

private
0 resetsCompose : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (first, second : Bool) -> (actor : name) ->
  (rows : name -> List (Binding key value)) -> (wanted : name) ->
  resetRows ne first actor (resetRows ne second actor rows) wanted = resetRows ne (first || second) actor rows wanted
resetsCompose ne False second actor rows wanted = Refl
resetsCompose ne True False actor rows wanted with (decEq @{ne} wanted actor)
  resetsCompose ne True False actor rows wanted | Yes _ = Refl
  resetsCompose ne True False actor rows wanted | No _ = Refl
resetsCompose ne True True actor rows wanted with (decEq @{ne} wanted actor) proof compared
  resetsCompose ne True True actor rows wanted | Yes _ = Refl
  resetsCompose ne True True actor rows wanted | No _ = rewrite compared in Refl

export
0 composeResetTracking : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (actor : name) -> (a, b : Bool) -> (f, g : PartialEffectMap name key value Unit) ->
  TracksReset ne actor a f -> TracksReset ne actor b g -> TracksReset ne actor (a || b) (partialCompose f g)
composeResetTracking ne actor a b f g left right input = case right input of
  (mid ** (runG, rowsG)) => case left mid of
    (output ** (runF, rowsF)) => (output ** (rewrite runG in runF, \wanted => trans (rowsF wanted)
      (trans (resetRespects ne a actor (bindings . effectTables mid)
        (resetRows ne b actor (bindings . effectTables input)) rowsG wanted)
        (resetsCompose ne a b actor (bindings . effectTables input) wanted))))

private
0 resetRowsCoherent : {name, key : Type} -> {value : key -> Type} ->
  (old, new : DecEq name) -> (clear : Bool) -> (actor : name) ->
  (rows : name -> List (Binding key value)) -> (wanted : name) ->
  resetRows old clear actor rows wanted = resetRows new clear actor rows wanted
resetRowsCoherent old new False actor rows wanted = Refl
resetRowsCoherent old new True actor rows wanted with (decEq @{old} wanted actor)
  resetRowsCoherent old new True actor rows wanted | Yes same with (decEq @{new} wanted actor)
    resetRowsCoherent old new True actor rows wanted | Yes same | Yes _ = Refl
    resetRowsCoherent old new True actor rows wanted | Yes same | No no = void (no same)
  resetRowsCoherent old new True actor rows wanted | No no with (decEq @{new} wanted actor)
    resetRowsCoherent old new True actor rows wanted | No no | Yes same = void (no same)
    resetRowsCoherent old new True actor rows wanted | No no | No _ = Refl

export
0 rebaseResetTracking : {name, key : Type} -> {value : key -> Type} ->
  (old, new : DecEq name) -> (actor : name) -> (clear : Bool) -> (map : PartialEffectMap name key value Unit) ->
  TracksReset old actor clear map -> TracksReset new actor clear map
rebaseResetTracking old new actor clear map tracks input = case tracks input of
  (out ** (run, rows)) => (out ** (run, \n => trans (rows n) (resetRowsCoherent old new clear actor (bindings . effectTables input) n)))

private
0 resetRowsCommute : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (a, b : Bool) -> (left, right : name) ->
  (rows : name -> List (Binding key value)) -> (wanted : name) ->
  resetRows ne a left (resetRows ne b right rows) wanted = resetRows ne b right (resetRows ne a left rows) wanted
resetRowsCommute ne False False left right rows wanted = Refl
resetRowsCommute ne False True left right rows wanted with (decEq @{ne} wanted right)
  resetRowsCommute ne False True left right rows wanted | Yes _ = Refl
  resetRowsCommute ne False True left right rows wanted | No _ = Refl
resetRowsCommute ne True False left right rows wanted with (decEq @{ne} wanted left)
  resetRowsCommute ne True False left right rows wanted | Yes _ = Refl
  resetRowsCommute ne True False left right rows wanted | No _ = Refl
resetRowsCommute ne True True left right rows wanted with (decEq @{ne} wanted left) proof first
  resetRowsCommute ne True True left right rows wanted | Yes _ with (decEq @{ne} wanted right) proof second
    resetRowsCommute ne True True left right rows wanted | Yes _ | Yes _ = Refl
    resetRowsCommute ne True True left right rows wanted | Yes _ | No _ = rewrite first in Refl
  resetRowsCommute ne True True left right rows wanted | No _ with (decEq @{ne} wanted right) proof second
    resetRowsCommute ne True True left right rows wanted | No _ | Yes _ = Refl
    resetRowsCommute ne True True left right rows wanted | No _ | No _ = rewrite first in Refl

private
0 unitEq : (left, right : Unit) -> left = right
unitEq () () = Refl

export
0 resetTrackingCommutes : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (left, right : name) -> (a, b : Bool) ->
  (f, g : PartialEffectMap name key value Unit) -> TracksReset ne left a f -> TracksReset ne right b g ->
  PartialCommute (EffectStateEquivalence ke) f g
resetTrackingCommutes ne ke left right a b f g l r input = case r input of
  (midR ** (ranR, rowsR)) => case l midR of
    (endL ** (ranLR, rowsLR)) => case l input of
      (midL ** (ranL, rowsL)) => case r midL of
        (endR ** (ranRL, rowsRL)) =>
          rewrite ranR in rewrite ranLR in rewrite ranL in rewrite ranRL in
            PartialDefined (MkEffectStateRelated (unitEq (effectAmbient endL) (effectAmbient endR))
              (\n => trans (rowsLR n) (trans (resetRespects ne a left (bindings . effectTables midR)
                (resetRows ne b right (bindings . effectTables input)) rowsR n)
                (trans (resetRowsCommute ne a b left right (bindings . effectTables input) n)
                  (sym (trans (rowsRL n) (resetRespects ne b right (bindings . effectTables midL)
                    (resetRows ne a left (bindings . effectTables input)) rowsL n)))))))

export
0 sameResetTracking : {name, key : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (mode : Bool) ->
  (f, g : PartialEffectMap name key value Unit) -> TracksReset ne actor mode f -> TracksReset ne actor mode g ->
  PartialMapsEquivalent (EffectStateEquivalence ke) f g
sameResetTracking ne ke actor mode f g l r origin = case l origin of
  (outL ** (runL, rowsL)) => case r origin of
    (outR ** (runR, rowsR)) => rewrite runL in rewrite runR in
      PartialDefined (MkEffectStateRelated (unitEq (effectAmbient outL) (effectAmbient outR))
        (\n => trans (rowsL n) (sym (rowsR n))))
