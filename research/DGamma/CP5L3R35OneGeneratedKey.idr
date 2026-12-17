module DGamma.CP5L3R35OneGeneratedKey

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R18MatchedResidentBirth
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R18ResidentBirthDemand
import DGamma.CP5L3R35GeneratedCoordinates
import Decidable.Equality

%default total
%unbound_implicits off

||| Admit a fixed input with one generated query coordinate per source.
||| The two unary packets carry original birth and uninterrupted residence;
||| neither packet carries a cross-endpoint match. Only after resolving a
||| concrete query are these packets opened and the directional match built.
public export
0 l3r35OneGeneratedKey :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {firstL, firstR, endL, endR : SystemState Nat Void (const Unit) Unit Void} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {opsL, opsR : List (Action Nat Void (const Unit) Unit Void)} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) ->
  (left : L3R15Cursor nameEq keyEq opsL endL) ->
  (right : L3R15Cursor nameEq keyEq opsR endR) ->
  (0 exactLeft : (the (first : SystemState Nat Void (const Unit) Unit Void ** Transitions first endL)
    (cutState left ** cutTape left)) = (firstL ** tapeL)) ->
  (0 exactRight : (the (first : SystemState Nat Void (const Unit) Unit Void ** Transitions first endR)
    (cutState right ** cutTape right)) = (firstR ** tapeR)) ->
  {rowsL, rowsR : GenerationEnvironment Nat} ->
  (0 liveL : leftFinalGenerations (generatedRegistrationTree inputs) = rowsL) ->
  (0 liveR : rightFinalGenerations (generatedRegistrationTree inputs) = rowsR) ->
  {actorL, actorR, siteL, siteR, parentL, parentR, parentSiteL, parentSiteR, slotL, slotR, tagL, tagR : Nat} ->
  {compL, compR : Component Void (const Unit) Unit Void} ->
  (0 coordsL : L3R35GeneratedCoordinates {end = endL} nameEq rowsL actorL siteL) ->
  (0 coordsR : L3R35GeneratedCoordinates {end = endR} nameEq rowsR actorR siteR) ->
  (0 forwardImage : actorR = renameForward (currentNameBijection (endpointRenaming inputs)) actorL) ->
  (0 backwardImage : actorL = renameBackward (currentNameBijection (endpointRenaming inputs)) actorR) ->
  (0 birthL : L3R17GeneratedBirth protocol left actorL siteL parentL parentSiteL slotL tagL compL) ->
  (0 birthR : L3R17GeneratedBirth protocol right actorR siteR parentR parentSiteR slotR tagR compR) ->
  (0 packetL : (resident : L3R18ResidentBirth protocol left rowsL actorL siteL parentL parentSiteL slotL tagL compL **
    nativeBirth resident = birthL)) ->
  (0 packetR : (resident : L3R18ResidentBirth protocol right rowsR actorR siteR parentR parentSiteR slotR tagR compR **
    nativeBirth resident = birthR)) ->
  (0 alignLR : L3R17AlignedBirth (L3R17BornGenerated birthL) (L3R17BornGenerated birthR)) ->
  (0 alignRL : L3R17AlignedBirth (L3R17BornGenerated birthR) (L3R17BornGenerated birthL)) ->
  L3R18FixedBirthEvidence protocol inputs
l3r35OneGeneratedKey {nameEq} {keyEq} {opsL} {opsR} {protocol} {rowsL} {rowsR}
  inputs left right exactLeft exactRight liveL liveR coordsL coordsR forwardImage backwardImage
  birthL birthR packetL packetR alignLR alignRL =
    MkL3R18FixedBirthEvidence opsL opsR left right exactLeft exactRight
      (rewrite liveL in rewrite liveR in serve {nameEq} {keyEq} {protocol}
        left right coordsL forwardImage birthL birthR packetL packetR alignLR)
      (rewrite liveR in rewrite liveL in serve {nameEq} {keyEq} {protocol}
        right left coordsR backwardImage birthR birthL packetR packetL alignRL)
  where
    0 serve : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
      {ops, peerOps : List (Action Nat Void (const Unit) Unit Void)} ->
      {end, peerEnd : SystemState Nat Void (const Unit) Unit Void} ->
      {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
      (source : L3R15Cursor nameEq keyEq ops end) ->
      (peer : L3R15Cursor nameEq keyEq peerOps peerEnd) ->
      {rows, peerRows : GenerationEnvironment Nat} ->
      {discarded : List (RegistrationGeneration Nat)} -> {image : Nat -> Nat} ->
      {sole, peerActor, soleSite, peerSite, owner, peerOwner, ownerSite, peerOwnerSite, slot, peerSlot, tag, peerTag : Nat} ->
      {comp, peerComp : Component Void (const Unit) Unit Void} ->
      (0 coords : L3R35GeneratedCoordinates {end} nameEq rows sole soleSite) ->
      (0 mapped : peerActor = image sole) ->
      (0 born : L3R17GeneratedBirth protocol source sole soleSite owner ownerSite slot tag comp) ->
      (0 peerBorn : L3R17GeneratedBirth protocol peer peerActor peerSite peerOwner peerOwnerSite peerSlot peerTag peerComp) ->
      (0 packet : (resident : L3R18ResidentBirth protocol source rows sole soleSite owner ownerSite slot tag comp **
        nativeBirth resident = born)) ->
      (0 peerPacket : (resident : L3R18ResidentBirth protocol peer peerRows peerActor peerSite peerOwner peerOwnerSite peerSlot peerTag peerComp **
        nativeBirth resident = peerBorn)) ->
      (0 aligned : L3R17AlignedBirth (L3R17BornGenerated born) (L3R17BornGenerated peerBorn)) ->
      L3R18ResidentBirthDemand protocol source peer rows peerRows discarded image
    serve {protocol} {rows} {peerRows} {image} {sole} {peerSite} {owner} {peerOwner} {ownerSite} {peerOwnerSite}
      {slot} {peerSlot} {tag} {peerTag} {comp} {peerComp}
      source peer coords mapped born peerBorn packet peerPacket aligned actor site parent cell current present generated _ =
        case coords actor site parent cell current present generated of
          Refl => case packet of
            (resident ** exact) => case peerPacket of
              (peerResident ** peerExact) =>
                replace {p = \target => L3R18MatchedResidentBirth protocol source peer rows peerRows sole target site} mapped
                  (MkL3R18MatchedResidentBirth peerSite owner peerOwner ownerSite peerOwnerSite slot peerSlot tag peerTag comp peerComp
                    resident peerResident (rewrite exact in rewrite peerExact in aligned))
