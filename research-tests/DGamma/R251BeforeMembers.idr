module DGamma.R251BeforeMembers

import DGamma.CP3
import Data.List.Elem

%default total
%unbound_implicits off

||| Membership positions witnessed by an ordering path within its roster.
public export
0 r251BeforeMembers : {name : Type} -> {earlier, later : name} -> {order : List name} ->
  BeforeIn earlier later order -> (Elem earlier order, Elem later order)
r251BeforeMembers (BeforeHere member) = (Here, There member)
r251BeforeMembers (BeforeThere rest) =
  (There (fst (r251BeforeMembers rest)), There (snd (r251BeforeMembers rest)))
