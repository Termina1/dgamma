module DGamma.CP5CanonicalPairedMultiplicity

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalControlSites
import DGamma.CP5CanonicalInputRoster
import DGamma.CP5CanonicalFiniteCardinality
import DGamma.CP5CanonicalPacketIdentity
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
0 uniqueOrdinals : {floor : Nat} -> {xs : List Nat} -> ByOrdinal id floor xs -> UniqueKeys xs
uniqueOrdinals NoOrdinals = UniqueNil
uniqueOrdinals (NextOrdinal earlier later) = UniqueCons (\seen => succNotLTEpred (ordinalBound later seen)) (uniqueOrdinals later)

private
0 mappedControlCountLE : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (stampL, stampR : RegistrationGeneration name) -> (kind : Bool) ->
  (map : LocatedGeneratedOrchestration name key world error value ne left -> LocatedGeneratedOrchestration name key world error value ne right) ->
  (back : LocatedGeneratedOrchestration name key world error value ne right -> LocatedGeneratedOrchestration name key world error value ne left) ->
  ((p : LocatedGeneratedOrchestration name key world error value ne left) -> generatedRemoval (map p) = generatedRemoval p) ->
  ((p : LocatedGeneratedOrchestration name key world error value ne left) -> generatedCurrent p = stampL -> generatedCurrent (map p) = stampR) ->
  ((p : LocatedGeneratedOrchestration name key world error value ne left) ->
    locatedActionOrdinal (generatedOccurrence (back (map p))) = locatedActionOrdinal (generatedOccurrence p)) ->
  LTE (length (stampedControlPositions ne kind stampL (l3r13ControlRoster ne 0 [] left)))
      (length (stampedControlPositions ne kind stampR (l3r13ControlRoster ne 0 [] right)))
mappedControlCountLE {name} {key} {world} {error} {value} ne left right stampL stampR kind map back sameKind sameStamp inverse =
  finiteInjectionCount sitesL sitesR (uniqueOrdinals (orderStampedSites ne kind stampL (l3r13ControlRoster ne 0 [] left) (scannedOrdinals ne 0 [] left)))
    (uniqueOrdinals (orderStampedSites ne kind stampR (l3r13ControlRoster ne 0 [] right) (scannedOrdinals ne 0 [] right))) siteImage covers injective
  where
    0 sitesL : List Nat
    sitesL = stampedControlPositions ne kind stampL (l3r13ControlRoster ne 0 [] left)
    0 sitesR : List Nat
    sitesR = stampedControlPositions ne kind stampR (l3r13ControlRoster ne 0 [] right)

    0 packetAt : (site : Nat) -> Elem site sitesL ->
      (packet : LocatedGeneratedOrchestration name key world error value ne left ** l3r13PacketRow packet = (site, kind, stampL))
    packetAt site member = l3r13ReifyControlPacket ne left (scanSiteOut ne kind stampL (l3r13ControlRoster ne 0 [] left) member)

    0 siteImage : (site : Nat) -> Elem site sitesL -> Nat
    siteImage site member = locatedActionOrdinal (generatedOccurrence (map (DPair.fst (packetAt site member))))

    0 covers : (site : Nat) -> (member : Elem site sitesL) -> Elem (siteImage site member) sitesR
    covers site member = cover (packetAt site member)
      where
        0 cover : (picked : (packet : LocatedGeneratedOrchestration name key world error value ne left ** l3r13PacketRow packet = (site, kind, stampL))) ->
          Elem (locatedActionOrdinal (generatedOccurrence (map (DPair.fst picked)))) sitesR
        cover (packet ** exact) = scanSiteIn ne kind stampR (l3r13ControlRoster ne 0 [] right)
          (replace {p = \row => Elem row (l3r13ControlRoster ne 0 [] right)}
            (cong2 (\k, s => (locatedActionOrdinal (generatedOccurrence (map packet)), k, s))
              (trans (sameKind packet) (cong (fst . snd) exact)) (sameStamp packet (cong (snd . snd) exact)))
            (l3r13ReadControlPacket ne right (map packet)))

    0 injective : (a, b : Nat) -> (pa : Elem a sitesL) -> (pb : Elem b sitesL) -> siteImage a pa = siteImage b pb -> a = b
    injective a b pa pb = imageInjective (packetAt a pa) (packetAt b pb)
      where
        0 imageInjective :
          (x : (p : LocatedGeneratedOrchestration name key world error value ne left ** l3r13PacketRow p = (a, kind, stampL))) ->
          (y : (p : LocatedGeneratedOrchestration name key world error value ne left ** l3r13PacketRow p = (b, kind, stampL))) ->
          locatedActionOrdinal (generatedOccurrence (map (DPair.fst x))) = locatedActionOrdinal (generatedOccurrence (map (DPair.fst y))) -> a = b
        imageInjective (x ** siteX) (y ** siteY) equal = trans (sym (cong fst siteX)) (trans (sym (inverse x))
          (trans (cong (\p => locatedActionOrdinal (generatedOccurrence (back p))) (generatedControlPacketUnique (map x) (map y) equal))
            (trans (inverse y) (cong fst siteY))))

||| Order-free A9 is a bijection of physical *copies* in each retained
||| generation/kind class. Its inverse laws compare positions, and packet
||| uniqueness makes those identities genuine finite injections even when
||| many controls repeat the same literal action.
export
0 pairedStampedControlMultiplicity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (mapping : RegistrationGenerationBijection name) -> GeneratedOrchestrationPaired name key world error value ne left right mapping ->
  (stamp : RegistrationGeneration name) -> (kind : Bool) ->
  length (stampedControlPositions ne kind stamp (l3r13ControlRoster ne 0 [] left)) =
  length (stampedControlPositions ne kind (generationForward mapping stamp) (l3r13ControlRoster ne 0 [] right))
pairedStampedControlMultiplicity ne left right mapping paired stamp kind = antisymmetric
  (mappedControlCountLE ne left right stamp (generationForward mapping stamp) kind (pairedForward paired) (pairedBackward paired)
    (pairedForwardKind paired)
    (\p, same => trans (sym (pairedForwardGeneration paired p)) (cong (generationForward mapping) same))
    (pairedLeftInverse paired))
  (mappedControlCountLE ne right left (generationForward mapping stamp) stamp kind (pairedBackward paired) (pairedForward paired)
    (pairedBackwardKind paired)
    (\p, same => trans (sym (pairedBackwardGeneration paired p)) (trans (cong (generationBackward mapping) same) (generationLeftInverse mapping stamp)))
    (pairedRightInverse paired))
