module DGamma.CP5L3R10WordSiteMember

import DGamma.CP5L3R10WordSite
import Data.List.Elem

%default total
%unbound_implicits off

||| Forget the ordinal only when a consumer explicitly asks for membership.
public export
0 l3r10WordSiteMember : {entry : Type} -> {site : Nat} -> {ops : List entry} -> {action : entry} ->
  L3R10WordSite site ops action -> Elem action ops
l3r10WordSiteMember L3R10WordHead = Here
l3r10WordSiteMember (L3R10WordTail later) = There (l3r10WordSiteMember later)
