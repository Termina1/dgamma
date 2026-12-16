module DGamma.CP5L3R13ThreeRowTransport

import DGamma.CP3
import DGamma.CP5L3R13ControlRowTransport
import Data.List.Elem

%default total
%unbound_implicits off

||| Pair three observed rows one by one on otherwise symbolic sides.
public export
0 l3r13ThreeRowTransport : {name : Type} ->
  {i, j, k : Nat} -> {ki, kj, kk : Bool} ->
  {a, b, c, x, y, z : RegistrationGeneration name} ->
  (stampMap : RegistrationGeneration name -> RegistrationGeneration name) ->
  (0 first : stampMap a = x) -> (0 second : stampMap b = y) -> (0 third : stampMap c = z) ->
  L3R13ControlRowTransport stampMap [(i, ki, a), (j, kj, b), (k, kk, c)] [(i, ki, x), (j, kj, y), (k, kk, z)]
l3r13ThreeRowTransport stampMap first second third _ Here = rewrite first in Here
l3r13ThreeRowTransport stampMap first second third _ (There Here) = rewrite second in There Here
l3r13ThreeRowTransport stampMap first second third _ (There (There Here)) = rewrite third in There (There Here)
l3r13ThreeRowTransport stampMap first second third _ (There (There (There later))) = absurd later
