module DGamma.R282OARequests

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R282OARequest

%default total
%unbound_implicits off

||| A finite worklist with an exact static request budget. Every element
||| mentions the same original source and the same two selected blocks.
public export
data R282OARequests :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source ->
  Nat -> Type where
  R282NoRequests :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    R282OARequests leftBlock rightBlock Z
  R282MoreRequests :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {n : Nat} -> R282OARequest leftBlock rightBlock -> R282OARequests leftBlock rightBlock n ->
    R282OARequests leftBlock rightBlock (S n)
