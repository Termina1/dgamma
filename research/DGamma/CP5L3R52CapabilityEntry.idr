module DGamma.CP5L3R52CapabilityEntry

import DGamma.Calculus
import Data.List.Elem

%default total
%unbound_implicits off

||| Read the dependent value at a literal position of a successful vector.
public export
l3r52CapabilityEntry : {key : Type} -> {value : key -> Type} -> {deps : List key} -> {wanted : key} ->
  DepValues key value deps -> Elem wanted deps -> value wanted
l3r52CapabilityEntry (OneDepValue received _) Here = received
l3r52CapabilityEntry (OneDepValue _ tail) (There later) = l3r52CapabilityEntry tail later
