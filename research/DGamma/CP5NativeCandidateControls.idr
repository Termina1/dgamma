module DGamma.CP5NativeCandidateControls

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13PacketRow
import DGamma.CP5L3R13ReadControlPacket
import DGamma.CP5L3R13ReifyControlPacket
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
ControlRow : Type -> Type
ControlRow name = (Nat, Bool, RegistrationGeneration name)

public export
ControlPair : Type -> Type
ControlPair name = (ControlRow name, ControlRow name)

||| The selected occurrence IDs pair the two actual control scans; repeated
||| retirements may carry equal payloads but must remain separate sites.
public export
record CandidateControlSites {0 name : Type} (mapping : RegistrationGenerationBijection name)
  (left, right : List (ControlRow name)) where
  constructor MkCandidateControlSites
  0 controlPairs : List (ControlPair name)
  0 leftPairSitesUnique : UniqueKeys (map (fst . fst) controlPairs)
  0 rightPairSitesUnique : UniqueKeys (map (fst . snd) controlPairs)
  0 leftControlRow : (source : ControlRow name) -> Elem source left ->
    (target : ControlRow name ** (Elem target right, Elem (source, target) controlPairs))
  0 rightControlRow : (target : ControlRow name) -> Elem target right ->
    (source : ControlRow name ** (Elem source left, Elem (source, target) controlPairs))
  0 controlPairKinds : (source, target : ControlRow name) -> Elem (source, target) controlPairs -> fst (snd target) = fst (snd source)
  0 controlPairStamps : (source, target : ControlRow name) -> Elem (source, target) controlPairs ->
    generationForward mapping (snd (snd source)) = snd (snd target)

private
0 rowUnique : {a, b : Type} -> (keyOf : a -> b) -> {rows : List a} -> {x, y : a} ->
  UniqueKeys (map keyOf rows) -> Elem x rows -> Elem y rows -> keyOf x = keyOf y -> x = y
rowUnique keyOf (UniqueCons fresh _) Here Here same = Refl
rowUnique {rows = _ :: tail} keyOf (UniqueCons fresh _) Here (There later) same =
  void (fresh (replace {p = \key => Elem key (map keyOf tail)} (sym same) (elemMap keyOf later)))
rowUnique {rows = _ :: tail} keyOf (UniqueCons fresh _) (There later) Here same =
  void (fresh (replace {p = \key => Elem key (map keyOf tail)} same (elemMap keyOf later)))
rowUnique keyOf (UniqueCons _ rest) (There a) (There b) same = rowUnique keyOf rest a b same

||| Reify paired native control roster rows as order-free A9. The inverse
||| laws concern sites, so no equality of dependent proof packets is needed.
export
0 candidateGeneratedPaired :
  {name, key, world, error : Type} -> {value : key -> Type} -> (ne : DecEq name) ->
  {initial, endL, endR : SystemState name key value world error} ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) -> (mapping : RegistrationGenerationBijection name) ->
  CandidateControlSites mapping (l3r13ControlRoster ne 0 [] left) (l3r13ControlRoster ne 0 [] right) ->
  GeneratedOrchestrationPaired name key world error value ne left right mapping
candidateGeneratedPaired {name} {key} {world} {error} {value} ne left right mapping sites =
  MkGeneratedOrchestrationPaired
    (\event => fst (forward event)) (\event => fst (backward event))
    (\event => controlPairKinds sites _ _ (snd (forward event)))
    (\event => controlPairStamps sites _ _ (snd (forward event)))
    (\event => sym (controlPairKinds sites _ _ (snd (backward event))))
    (\event => trans (cong (generationBackward mapping) (sym (controlPairStamps sites _ _ (snd (backward event)))))
      (generationLeftInverse mapping _))
    inverseL inverseR
  where
    0 forward : (source : LocatedGeneratedOrchestration name key world error value ne left) ->
      (target : LocatedGeneratedOrchestration name key world error value ne right **
        Elem (l3r13PacketRow source, l3r13PacketRow target) (controlPairs sites))
    forward source = case leftControlRow sites (l3r13PacketRow source) (l3r13ReadControlPacket ne left source) of
      (row ** (exists, matched)) => case l3r13ReifyControlPacket ne right exists of
        (target ** exact) => (target ** replace {p = \peer => Elem (l3r13PacketRow source, peer) (controlPairs sites)} (sym exact) matched)

    0 backward : (target : LocatedGeneratedOrchestration name key world error value ne right) ->
      (source : LocatedGeneratedOrchestration name key world error value ne left **
        Elem (l3r13PacketRow source, l3r13PacketRow target) (controlPairs sites))
    backward target = case rightControlRow sites (l3r13PacketRow target) (l3r13ReadControlPacket ne right target) of
      (row ** (exists, matched)) => case l3r13ReifyControlPacket ne left exists of
        (source ** exact) => (source ** replace {p = \peer => Elem (peer, l3r13PacketRow target) (controlPairs sites)} (sym exact) matched)

    0 inverseL : (event : LocatedGeneratedOrchestration name key world error value ne left) ->
      locatedActionOrdinal (generatedOccurrence (fst (backward (fst (forward event))))) = locatedActionOrdinal (generatedOccurrence event)
    inverseL event = cong (fst . fst) (rowUnique (fst . snd) (rightPairSitesUnique sites)
      (snd (backward (fst (forward event)))) (snd (forward event)) Refl)

    0 inverseR : (event : LocatedGeneratedOrchestration name key world error value ne right) ->
      locatedActionOrdinal (generatedOccurrence (fst (forward (fst (backward event))))) = locatedActionOrdinal (generatedOccurrence event)
    inverseR event = cong (fst . snd) (rowUnique (fst . fst) (leftPairSitesUnique sites)
      (snd (forward (fst (backward event)))) (snd (backward event)) Refl)
