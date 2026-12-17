module DGamma.R269LocalAttachedRelease

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R269LocalHit
import DGamma.R269LocalReleaseGuard

%default total
%unbound_implicits off

||| Export the local release witness, not an ordered bundle, canonical
||| placement, or ownership claim about the containing replay prefix.
public export
0 r269LocalAttachedRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, end, first, bound : SystemState name key value world error} ->
  {tape : Transitions initial final} -> {front : Transitions initial start} -> {segment : Transitions start end} ->
  {owner : name} -> {core : Transitions first bound} -> {component : Component key value world error} ->
  {release : AttachedRelease name key world error value nameEq owner core component} ->
  {hit : LocatedActionOccurrence (ORemove (releasedChild release)) tape} ->
  {local : R269LocalHit front segment hit} -> R269LocalReleaseGuard {keyEq} release local ->
  AttachedRelease name key world error value nameEq owner segment component
r269LocalAttachedRelease {release} {local} guard =
  MkAttachedRelease (releasedChild release) (localRow guard) (localHit local) (localFound guard)
    (localChildOf guard) (sharedProvision release) (localChildDeclares guard) (localRootDeclares guard)
