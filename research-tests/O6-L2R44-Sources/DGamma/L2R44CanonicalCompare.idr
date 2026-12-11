module DGamma.L2R44CanonicalCompare

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import Data.List.Quantifiers
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R23ChainWord
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R31QuietPrefix
import DGamma.L2R32QuietReachedCapital
import DGamma.L2R41ReleaseScript
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R42NormalLaws
import DGamma.L2R42RosterOrder
import DGamma.L2R44SourceChoice
import DGamma.L2R44CanonicalRun

%default total
%unbound_implicits off

||| Phase evidence on the actual reached tape, at the physical source
||| release-window length. The catalog component remains conditional
||| per forced entry; the terminal root pack and total zero are real.
export
0 canonicalPhasesAtOriginalCut : {key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq Nat} -> {ke : DecEq key} -> {owner, seed : Nat} -> {comp : Component key value world error} ->
  {ambient : world} -> {source : Registry Nat key value world error} -> {roots : List (Nat, Component key value world error)} ->
  {initial : SystemState Nat key value world error} -> {before : List Nat} -> {oldEnd : SystemState Nat key value world error} ->
  {stem : OpenBeforeSiblingReleases Nat key world error value ne ke owner initial (MkSystemState ambient source)} ->
  (input : ReadyReleaseSource ne ke owner seed comp {ambient} {source} {roots} {initial} stem before oldEnd) ->
  (result : CanonicalReleaseReturn input) ->
  QuietPrefixReachedPhases Nat key world error value ne ke ((seed, comp) :: roots)
    (canonicalWhole input result) (transitionCount (ownerRosterTape stem) + length before)
canonicalPhasesAtOriginalCut {ne} {ke} {seed} {comp} {roots} {stem} input (actor ** result) =
  replace {p = QuietPrefixReachedPhases Nat key world error value ne ke ((seed, comp) :: roots)
    (canonicalWhole input (actor ** result))}
    (cong (transitionCount (ownerRosterTape stem) +)
      (sym (releaseOrderLength (anchoredReleaseScript actor (computedWord result)))))
    (normalizedPhases result)
