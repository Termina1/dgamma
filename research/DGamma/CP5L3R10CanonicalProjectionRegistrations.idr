module DGamma.CP5L3R10CanonicalProjectionRegistrations

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5L3R10CheckedWordSite
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10LocateCheckedWordSite
import DGamma.CP5L3R10TerminalActionSites
import DGamma.CP5L3R10OriginalBirthAccounting
import DGamma.CP5L3R10OriginalWithdrawnBirth
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The complete CP3 generated-registration accounting record, indexed by
||| the actual original and terminal projection. It is not yet a claim that
||| a frozen CanonicalSchedule selected that terminal projection.
public export
0 l3r10CanonicalProjectionRegistrations : (side : Bool) ->
  CanonicalRegistrationCorrespondence
    (DPair.fst (DPair.snd (l3r7FixtureReach side)))
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side)))
    [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]
l3r10CanonicalProjectionRegistrations side = MkCanonicalRegistrationCorrespondence
  (\birth => void (impossibleTerminal birth))
  (\birth => Left (l3r10OriginalBirthAccounting side birth))
  (\left, right, same => void (impossibleTerminal left))
  (\stamp, member => case removed stamp member of
    (parent ** (component ** (birth ** (exact, noProjected)))) =>
      (parent ** component ** birth ** (exact, \p, c, occurrence, _ => noProjected p c occurrence)))
  where
    0 caseConflict : True = False -> Void
    caseConflict Refl impossible

    0 impossibleTerminal : {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
      LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) -> Void
    impossibleTerminal birth = case l3r10TerminalActionSites side (generatedRegistrationActionOccurrence birth) of
      Left (_, action) => caseConflict (cong isGeneratedRegistrationAction action)
      Right (_, action) => caseConflict (cong isGeneratedRegistrationAction action)

    0 removed : (stamp : RegistrationGeneration Nat) ->
      Elem stamp [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4] ->
      (parent : Nat ** component : Component Void (const Unit) Unit Void **
        occurrence : LocatedGeneratedRegistration (generationName stamp) parent component
          (DPair.fst (DPair.snd (l3r7FixtureReach side))) **
        (registrationGeneration occurrence = stamp,
          (projectedParent : Nat) -> (projectedComponent : Component Void (const Unit) Unit Void) ->
          LocatedGeneratedRegistration (generationName stamp) projectedParent projectedComponent
            (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True side))) -> Void))
    removed stamp member = case l3r10OriginalWithdrawnBirth side stamp member of
      (parent ** (component ** (occurrence ** exact))) =>
        (parent ** component ** occurrence ** (exact, \_, _, projected => impossibleTerminal projected))
