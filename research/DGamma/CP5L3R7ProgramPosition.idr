module DGamma.CP5L3R7ProgramPosition

import Data.Fin
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Read back the exact static position selected by an actual occurrence
||| proof. This does not claim that the callback at that position fired.
export
0 l3r7ProgramPosition : {item : Type} -> {chosen : item} -> {program : List item} ->
  (0 member : Elem chosen program) ->
  (position : Fin (length program) ** index' program position = chosen)
l3r7ProgramPosition Here = (FZ ** Refl)
l3r7ProgramPosition (There later) = case l3r7ProgramPosition later of
  (position ** exact) => (FS position ** exact)
