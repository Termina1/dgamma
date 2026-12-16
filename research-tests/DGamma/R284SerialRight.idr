module DGamma.R284SerialRight

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.R280LeftNextCell
import DGamma.R282OARequest
import DGamma.R282OARequests

import DGamma.Metatheory
import DGamma.Coeffects
import DGamma.R278ExactOccurrenceSplit

%default total
%unbound_implicits off

||| Input roster only. Each real indexed request repeats the same source
||| left cut and uses the next original opening-inclusive right cut.
||| Serial original positions need not be adjacent on any reached tape.
public export
data R284SerialRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> R282OARequest leftBlock rightBlock -> R282OARequests leftBlock rightBlock n -> Type where
  R284SerialEnd :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {anchor : R282OARequest leftBlock rightBlock} -> R284SerialRight anchor (R282NoRequests {leftBlock} {rightBlock})
  R284SerialNext :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
    {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
    {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
    {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
    {n : Nat} -> {anchor, candidate : R282OARequest leftBlock rightBlock} ->
    {rest : R282OARequests leftBlock rightBlock n} ->
    (0 sameLeft : transitionCount (fst (leftNativeCut (originalRoute anchor))) =
      transitionCount (fst (leftNativeCut (originalRoute candidate)))) ->
    (0 serialRight : S (transitionCount (fst (rightNativeCut (originalRoute anchor)))) =
      transitionCount (fst (rightNativeCut (originalRoute candidate)))) ->
    R284SerialRight candidate rest -> R284SerialRight anchor (R282MoreRequests candidate rest)
