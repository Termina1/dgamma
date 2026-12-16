module DGamma.CP5L3R10WordSite

%default total
%unbound_implicits off

||| One precise physical position in a checked word; distinct equal actions
||| at different positions remain distinct. This is not a scanner result.
public export
data L3R10WordSite : {entry : Type} -> Nat -> List entry -> entry -> Type where
  L3R10WordHead : {entry : Type} -> {action : entry} -> {rest : List entry} ->
    L3R10WordSite Z (action :: rest) action
  L3R10WordTail : {entry : Type} -> {action, first : entry} -> {rest : List entry} -> {site : Nat} ->
    L3R10WordSite site rest action -> L3R10WordSite (S site) (first :: rest) action
