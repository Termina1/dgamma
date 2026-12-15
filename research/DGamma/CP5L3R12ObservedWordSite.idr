module DGamma.CP5L3R12ObservedWordSite

import DGamma.CP5L3R10WordSite
import DGamma.Metatheory
import Data.List

%default total
%unbound_implicits off

||| Reify a raw observation at its given coordinate; equal actions at other
||| positions do not affect the certificate.
public export
0 l3r12ObservedWordSite : {entry : Type} -> {selected : entry} ->
  (site : Nat) -> (word : List entry) ->
  (0 observed : head' (drop site word) = Just selected) -> L3R10WordSite site word selected
l3r12ObservedWordSite Z [] Refl impossible
l3r12ObservedWordSite (S site) [] Refl impossible
l3r12ObservedWordSite {selected} Z (first :: rest) observed =
  replace {p = L3R10WordSite Z (first :: rest)} (justInjective observed) L3R10WordHead
l3r12ObservedWordSite (S site) (first :: rest) observed =
  L3R10WordTail (l3r12ObservedWordSite site rest observed)
