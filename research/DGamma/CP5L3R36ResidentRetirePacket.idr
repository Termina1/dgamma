module DGamma.CP5L3R36ResidentRetirePacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R17FreshAtCheckedInsert
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R36CursorPrefixScan
import DGamma.CP5L3R36LocateStampedSuffixRetire
import DGamma.CP5L3R36NativeActionOccurs
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift a located post-birth retirement to A9's actual original trace.
||| The checked insertion, empty-origin prefix, and resident stamp scan
||| meet at the same successor of that birth; no raw-name reuse is assumed away.
public export
0 l3r36ResidentRetirePacket :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq ops end} ->
  {live : GenerationEnvironment Nat} -> {child, site, parent, parentSite, slot, tag : Nat} ->
  {component : Component Void (const Unit) Unit Void} ->
  (resident : L3R18ResidentBirth protocol origin live child site parent parentSite slot tag component) ->
  LocatedActionOccurrence (ORetire child) (cutTape (l3r15PopCursor (birthCursor (nativeBirth resident)))) ->
  (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq (cutTape origin) **
    (generatedRemoval packet = False, generatedCurrent packet = MkRegistrationGeneration child site, generatedActor packet = child))
l3r36ResidentRetirePacket {nameEq} {keyEq} {origin} {live} {end} {child} {site} {parent} {component} resident located =
  start (birthCursor (nativeBirth resident)) (nativePrefix (nativeBirth resident)) (stampScan resident) (unbroken resident)
    (l3r36NativeActionOccurs located)
  where
    0 start : {rest : List (Action Nat Void (const Unit) Unit Void)} ->
      {birthLive : GenerationEnvironment Nat} ->
      (cursor : L3R15Cursor nameEq keyEq (OInsert child (ChildOf parent) component :: rest) end) ->
      L3R17CursorPrefix origin site birthLive cursor ->
      GenerationTraceScan nameEq (S site)
        (advanceGenerationEnvironment @{nameEq} site (OInsert child (ChildOf parent) component) birthLive)
        (cutTape (l3r15PopCursor cursor)) (finalOrdinal resident) live ->
      L3R17LiveTail nameEq child (cutTape (l3r15PopCursor cursor)) ->
      ActionOccurs (ORetire child) (cutTape (l3r15PopCursor cursor)) ->
      (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq (cutTape origin) **
        (generatedRemoval packet = False, generatedCurrent packet = MkRegistrationGeneration child site, generatedActor packet = child))
    start cursor@(MkL3R15Cursor before _ (L3R7CheckedNext {middle} _ insertTag checked _ _ nativeSuffix))
      earlier scanned residence occurred =
        case l3r36CursorPrefixScan (L3R17PrefixNext cursor earlier) of
          (prior ** (split, beforeScan)) =>
            l3r36LocateStampedSuffixRetire child parent (MkRegistrationGeneration child site) prior split beforeScan scanned
              reflexive (sameStamp resident) (fst (l3r7CheckedWordCapital nativeSuffix)) residence
              (freshFiber component (ChildOf parent))
              (snd (l3r17FreshAtCheckedInsert nameEq keyEq child (ChildOf parent) component before middle insertTag checked))
              Refl occurred
