module DGamma.CP5L3R10ConsumeSiteLaw

import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10WordSiteLaws
import Data.Nat

%default total
%unbound_implicits off

||| Specialize the word's pointwise laws at a supplied actual position. The
||| ordinal proof accounts for the shift into the suffix explicitly.
public export
0 l3r10ConsumeSiteLaw :
  {entry : Type} -> {law : Nat -> entry -> Type} -> {start, site : Nat} ->
  {ops : List entry} -> {action : entry} ->
  L3R10WordSite site ops action -> L3R10WordSiteLaws law start ops -> law (start + site) action
l3r10ConsumeSiteLaw {law} {start} {action} L3R10WordHead (L3R10WordLawsNext found later) =
  replace {p = \n => law n action} (sym (plusZeroRightNeutral start)) found
l3r10ConsumeSiteLaw {law} {start} {action} (L3R10WordTail {site = laterSite} atTail) (L3R10WordLawsNext found later) =
  replace {p = \n => law n action} (plusSuccRightSucc start laterSite) (l3r10ConsumeSiteLaw atTail later)
