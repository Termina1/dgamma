module DGamma.CP5L3R52ViewProviderAt

import DGamma.Calculus
import Data.List.Elem

%default total
%unbound_implicits off

||| Provider coordinate at a literal dependency position.
public export
l3r52ViewProviderAt : {name, key : Type} -> {deps : List key} -> {wanted : key} ->
  View name deps -> Elem wanted deps -> name
l3r52ViewProviderAt (ProviderView provider _) Here = provider
l3r52ViewProviderAt (ProviderView _ tail) (There later) = l3r52ViewProviderAt tail later
