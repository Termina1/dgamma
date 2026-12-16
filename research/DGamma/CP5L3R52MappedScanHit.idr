module DGamma.CP5L3R52MappedScanHit

import DGamma.CP3
import Data.Maybe
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Read the supplied map at two actual successful scan results.
public export
0 l3r52MappedScanHit : {name : Type} -> (raw : NameBijection name) ->
  {left, right : Maybe name} -> {providerL, providerR : name} ->
  map (renameForward raw) left = right -> left = Just providerL -> right = Just providerR ->
  renameForward raw providerL = providerR
l3r52MappedScanHit raw mapped foundL foundR =
  justInjective (trans (sym (cong (map (renameForward raw)) foundL)) (trans mapped foundR))
