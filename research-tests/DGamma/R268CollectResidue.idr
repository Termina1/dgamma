module DGamma.R268CollectResidue

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266NativeAdvance
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner

%default total
%unbound_implicits off

||| Follow the accepted walk. The terminal zero-width stop and the first
||| local refusal each retain their own sites; each successful edge is
||| prepended only to the crossed part of the original source core.
public export
0 r268CollectResidue : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) ->
  R268TerminalOwner core (r266CrossedWidth walk) (r266ResidualEnd walk)
r268CollectResidue {start} {core} (R266WidthDone sites) =
  MkR268TerminalOwner (MkR268NativeCut start NoTransitions core Refl Refl) sites
r268CollectResidue {start} (R266WidthStop {edge} {rest} sites _ _ _) =
  MkR268TerminalOwner (MkR268NativeCut start NoTransitions (MoreTransitions edge rest) Refl Refl) sites
r268CollectResidue (R266WidthMove {edge} {rest} sites head tag crossed later) =
  read (r266ResidualEnd later) Refl (r268CollectResidue later)
  where
    0 read : (seen : R266ResidualTerminal (returnedRoot crossed)) -> (0 observed : r266ResidualEnd later = seen) ->
      R268TerminalOwner rest (r266CrossedWidth later) seen ->
      R268TerminalOwner (MoreTransitions edge rest) (S (r266CrossedWidth later))
        (r266ResidualEnd (R266WidthMove sites head tag crossed later))
    read (MkR266ResidualTerminal ending next history) observed
        (MkR268TerminalOwner (MkR268NativeCut stop segment remaining count decomposes) retained) =
      rewrite observed in MkR268TerminalOwner
        (MkR268NativeCut stop (MoreTransitions edge segment) remaining (cong S count)
          (cong (MoreTransitions edge) decomposes)) retained
