module DGamma.R269NativeReadWidth

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R269EdgeWordWidth

%default total
%unbound_implicits off

||| The actually read native segment and the surviving source segment
||| have the same physical width, not just the same number of births.
public export
0 r269NativeReadWidth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, start, end : SystemState name key value world error} ->
  (source : Transitions first last) -> {suffix : Transitions start end} ->
  (reached : R268ReadWord suffix (r268EdgeWord source)) -> transitionCount (cutFront (readSplit reached)) = transitionCount source
r269NativeReadWidth source reached = trans (cutWidth (readSplit reached)) (r269EdgeWordWidth source)
