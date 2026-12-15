module DGamma.CP5L3R20RepeatedOpenings

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20NativeOpening
import DGamma.CP5L3R20OpeningAdvances
import DGamma.CP5L3R20OpeningCountStep
import DGamma.CP5L3R20PrefixExtension
import DGamma.CP5L3R20PriorOpenings
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| On one actual tape, two openings of one generation have strictly
||| increasing local episode ranks if the later prefix includes the first
||| opening. This is not a uniqueness theorem for cross-tape matchings.
public export
0 l3r20RepeatedOpenings :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {owner, birth, earlierSite, laterSite, earlierRank, laterRank : Nat} ->
  (first : L3R20NativeOpening origin owner birth earlierSite earlierRank) ->
  (later : L3R20NativeOpening origin owner birth laterSite laterRank) ->
  L3R20PrefixExtension (L3R17PrefixNext (beforeCut first) (openingPrefix first)) (openingPrefix later) ->
  LT earlierRank laterRank
l3r20RepeatedOpenings {nameEq} {keyEq} {end} {origin} {owner} {birth} {laterRank} first later extended =
  replace {p = \n => LTE n laterRank} (l3r20OpeningAdvances first)
    (replace {p = LTE (l3r20PriorOpenings (MkRegistrationGeneration owner birth)
      (L3R17PrefixNext (beforeCut first) (openingPrefix first)))} (exactEpisode later) (monotone extended))
  where
    0 monotone :
      {opsA, opsB : List (Action Nat Void (const Unit) Unit Void)} ->
      {siteA, siteB : Nat} -> {liveA, liveB : GenerationEnvironment Nat} ->
      {cutA : L3R15Cursor nameEq keyEq opsA end} -> {cutB : L3R15Cursor nameEq keyEq opsB end} ->
      {a : L3R17CursorPrefix origin siteA liveA cutA} -> {b : L3R17CursorPrefix origin siteB liveB cutB} ->
      L3R20PrefixExtension a b ->
      LTE (l3r20PriorOpenings (MkRegistrationGeneration owner birth) a)
          (l3r20PriorOpenings (MkRegistrationGeneration owner birth) b)
    monotone (L3R20SamePrefix _) = reflexive
    monotone (L3R20LaterPrefix cursor earlier more) = transitive (monotone more)
      (l3r20OpeningCountStep (MkRegistrationGeneration owner birth) cursor earlier)
