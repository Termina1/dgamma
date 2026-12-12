module DGamma.R238WholeIdentity

import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R222SerialCheckedReplay
import DGamma.R222SerialReplayR214
import DGamma.R237AlignedTapeIdentity
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| For a successful whole-word result, its native end and tape agree
||| literally with an independently aligned same-dictionary reference.
public export
0 r238WholeReplayIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, refEnd : SystemState name key value world error} ->
  {reference : Transitions first refEnd} ->
  AlignedTransitions name key world error value nameEq keyEq reference ->
  {requests : List (Action name key value world error)} ->
  (returned : MacroAlignedReplay name key world error value nameEq keyEq first requests) ->
  macroNativeWord reference = requests ->
  the (end : SystemState name key value world error ** Transitions first end)
    (refEnd ** reference) = (alignedReplayEnd returned ** alignedReplayTrace returned)
r238WholeReplayIdentity nameEq keyEq aligned returned requestsExact =
  r237AlignedWordIdentity nameEq keyEq aligned (alignedReplayDictionaries returned)
    (trans requestsExact (sym (alignedReplayExactWord returned)))
