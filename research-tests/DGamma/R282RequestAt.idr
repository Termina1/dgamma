module DGamma.R282RequestAt

import Data.Fin
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R282OARequest
import DGamma.R282OARequests

%default total
%unbound_implicits off

||| Recover the exact request by its structural position, never a label.
public export
0 r282RequestAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> Fin n -> R282OARequests leftBlock rightBlock n -> R282OARequest leftBlock rightBlock
r282RequestAt FZ (R282MoreRequests head _) = head
r282RequestAt (FS at) (R282MoreRequests _ tail) = r282RequestAt at tail
