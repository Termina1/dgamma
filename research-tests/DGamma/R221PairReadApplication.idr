module DGamma.R221PairReadApplication

%default total
%unbound_implicits off

||| Apply an occurrence transport to one observed input coordinate while
||| retaining the returned dependent occurrence, not merely its ordinal.
export
0 r221ApplyLocatedAt :
  {departure, arrival : Type} -> {remainder : departure -> arrival -> Type} ->
  (start : departure -> Nat) -> (finish : arrival -> Nat) ->
  (coordinate : Nat -> Nat) -> (point : Nat) ->
  ((input : departure) -> (hit : arrival ** (finish hit = coordinate (start input), remainder input hit))) ->
  (source : (input : departure ** start input = point)) ->
  (hit : arrival ** finish hit = coordinate point)
r221ApplyLocatedAt start finish coordinate point carry (source ** startsAt) =
  case carry source of
    (hit ** (arrivesAt, detail)) => (hit ** trans arrivesAt (cong coordinate startsAt))
