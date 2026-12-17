module DGamma.R268ReadOnEqualSuffix

import DGamma.Calculus
import DGamma.R268ReadWord

%default total
%unbound_implicits off

||| Transport a read only along literal equality of the dependent cut
||| state and suffix; equal words or equivalent worlds do not suffice.
public export
0 r268ReadOnEqualSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {last : SystemState name key value world error} ->
  {left, right : (state : SystemState name key value world error ** Transitions state last)} ->
  {word : List (Action name key value world error, RuleTag)} ->
  left = right -> R268ReadWord (DPair.snd right) word -> R268ReadWord (DPair.snd left) word
r268ReadOnEqualSuffix Refl seen = seen
