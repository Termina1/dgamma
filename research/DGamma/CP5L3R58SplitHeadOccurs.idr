module DGamma.CP5L3R58SplitHeadOccurs

import DGamma.Calculus
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Embed the physical head under exactly this original prefix.
public export
0 l3r58SplitHeadOccurs :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  {whole : Transitions first last} ->
  (prior : Transitions first before) -> (hop : Transition before afterState) ->
  (remaining : Transitions afterState last) ->
  appendTransitions prior (MoreTransitions hop remaining) = whole -> OccursIn hop whole
l3r58SplitHeadOccurs prior hop remaining split = replace {p = OccursIn hop} split
  (l3r51OccursAfterAppend prior (MoreTransitions hop remaining) OccursHere)
