module DGamma.CP5L3R40RetireCriterion

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R36ReadMatchedRetirePacket
import DGamma.CP5L3R36RetirementAtOriginal
import DGamma.CP5L3R40RetireAtStamp
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact pointwise lower bound for the retirement bit at a mapped pair.
||| A real same-stamp Retire forces the bit; True locates a real Retire.
||| No occurrence inverse, Remove matching, order or endpoint relation is
||| used to prove sufficiency. The only history operation is the image.
public export
0 l3r40RetireCriterion :
  {name, key, world, error : Type} -> {value : key -> Type} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions initial endL} -> {tapeR : Transitions initial endR} ->
  {liveL, liveR : GenerationEnvironment name} -> {actorL, actorR : name} ->
  {stamp : RegistrationGeneration name} -> {cellL, cellR : Fiber name key value world error} ->
  (history : RegistrationGenerationBijection name) ->
  L3R36RetirementAtOriginal nameEq keyEq tapeL liveL actorL stamp cellL ->
  L3R36RetirementAtOriginal nameEq keyEq tapeR liveR actorR (generationForward history stamp) cellR ->
  ( retired cellL = retired cellR ->
    ( L3R40RetireAtStamp nameEq tapeL stamp -> L3R40RetireAtStamp nameEq tapeR (generationForward history stamp),
      L3R40RetireAtStamp nameEq tapeR (generationForward history stamp) -> L3R40RetireAtStamp nameEq tapeL stamp ),
    ( L3R40RetireAtStamp nameEq tapeL stamp -> L3R40RetireAtStamp nameEq tapeR (generationForward history stamp) ) ->
    ( L3R40RetireAtStamp nameEq tapeR (generationForward history stamp) -> L3R40RetireAtStamp nameEq tapeL stamp ) ->
    retired cellL = retired cellR )
l3r40RetireCriterion {nameEq} {tapeL} {tapeR} {actorL} {actorR} {stamp} {cellL} {cellR} history rowL rowR =
  (\equal => (\occurred => locateR (trans (sym equal) (readL occurred)),
              \occurred => locateL (trans equal (readR occurred))),
   \toR, toL => compareBits toR toL (retired cellL) (retired cellR) Refl Refl)
  where
    0 readL : L3R40RetireAtStamp nameEq tapeL stamp -> retired cellL = True
    readL (packet ** (kind, stamped)) = l3r36ReadMatchedRetirePacket (retirementTapeAligned rowL)
      (retirementTapeScan rowL) actorL stamp (retirementStampFound rowL) cellL (retirementCellFound rowL) packet kind stamped

    0 readR : L3R40RetireAtStamp nameEq tapeR (generationForward history stamp) -> retired cellR = True
    readR (packet ** (kind, stamped)) = l3r36ReadMatchedRetirePacket (retirementTapeAligned rowR)
      (retirementTapeScan rowR) actorR (generationForward history stamp) (retirementStampFound rowR)
      cellR (retirementCellFound rowR) packet kind stamped

    0 locateL : retired cellL = True -> L3R40RetireAtStamp nameEq tapeL stamp
    locateL applied = case locateWhenRetired rowL applied of
      (packet ** (kind, stamped, _)) => (packet ** (kind, stamped))

    0 locateR : retired cellR = True -> L3R40RetireAtStamp nameEq tapeR (generationForward history stamp)
    locateR applied = case locateWhenRetired rowR applied of
      (packet ** (kind, stamped, _)) => (packet ** (kind, stamped))

    0 compareBits :
      (L3R40RetireAtStamp nameEq tapeL stamp -> L3R40RetireAtStamp nameEq tapeR (generationForward history stamp)) ->
      (L3R40RetireAtStamp nameEq tapeR (generationForward history stamp) -> L3R40RetireAtStamp nameEq tapeL stamp) ->
      (observedL, observedR : Bool) -> retired cellL = observedL -> retired cellR = observedR -> retired cellL = retired cellR
    compareBits _ _ False False foundL foundR = trans foundL (sym foundR)
    compareBits _ _ True True foundL foundR = trans foundL (sym foundR)
    compareBits toR _ True False foundL foundR = case trans (sym foundR) (readR (toR (locateL foundL))) of Refl impossible
    compareBits _ toL False True foundL foundR = case trans (sym foundL) (readL (toL (locateR foundR))) of Refl impossible
