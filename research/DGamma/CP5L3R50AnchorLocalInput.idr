module DGamma.CP5L3R50AnchorLocalInput

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only the anchor's ambient and its own restricted actor row feed the
||| literal callback. Other rows matter here only through capability reads.
public export
l3r50AnchorLocalInput :
  {name, key, world : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (provision : CoeffectSpec key) -> (actor : name) ->
  EffectState name key value world -> LocalState key value world provision
l3r50AnchorLocalInput keyEq provision actor anchor =
  MkLocalState (effectAmbient anchor)
    (restrictOwnedPreservingOrder @{keyEq} provision (effectTables anchor actor))
