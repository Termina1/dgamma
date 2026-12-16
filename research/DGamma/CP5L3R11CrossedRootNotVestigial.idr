module DGamma.CP5L3R11CrossedRootNotVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R11CrossedExactDiscardRoster
import DGamma.CP5L3R11CrossedRegistrationLive
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root 0's actual current stamp is not in the supplied scanner's exact
||| discarded roster. This excludes the vestigial alternative on both sides.
public export
0 l3r11CrossedRootNotVestigial : (sideL, sideR : Bool) ->
  {mapping : RegistrationGenerationBijection Nat} ->
  (registered : RegistrationCorrespondenceByGeneration (the (DecEq Nat) %search) mapping
    (DPair.fst (DPair.snd (l3r7FixtureReach sideL))) (DPair.fst (DPair.snd (l3r7FixtureReach sideR)))) ->
  ( VestigialEndpointGeneration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (leftFinalGenerations registered) (leftDeletedGenerations registered)
      0 (DPair.fst (l3r7FixtureReach sideL)) -> Void,
    VestigialEndpointGeneration Nat Void Unit Void (const Unit)
      (the (DecEq Nat) %search) (the (DecEq Void) %search)
      (rightFinalGenerations registered) (rightDeletedGenerations registered)
      0 (DPair.fst (l3r7FixtureReach sideR)) -> Void)
l3r11CrossedRootNotVestigial sideL sideR {mapping} registered =
  case l3r11CrossedRegistrationLive sideL sideR registered of
    (liveL, liveR) => case l3r11CrossedExactDiscardRoster sideL sideR mapping
      (generationTraceCorrespondence registered) (MkRegistrationGeneration 0 0) of
      ((onlyL, _), (onlyR, _)) =>
        ( \packet => noRoot (onlyL (replace {p = \stamp => Elem stamp (leftDeletedGenerations registered)}
            (justInjective (trans (sym (vestigialGenerationCurrent packet))
              (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 0) liveL))) (vestigialBirthDiscarded packet))),
          \packet => noRoot (onlyR (replace {p = \stamp => Elem stamp (rightDeletedGenerations registered)}
            (justInjective (trans (sym (vestigialGenerationCurrent packet))
              (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 0) liveR))) (vestigialBirthDiscarded packet))))
  where
    0 noRoot : Elem (the (RegistrationGeneration Nat) (MkRegistrationGeneration 0 0))
      [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] -> Void
    noRoot Here impossible
    noRoot (There Here) impossible
    noRoot (There (There Here)) impossible
    noRoot (There (There (There none))) = absurd none
