module DGamma.CP5L3R10OriginalBirthAccounting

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

||| Exhaust original generated occurrences at their physical ordinals. The
||| list is the order of the two proposed deletion steps: inner grandchild
||| first, then the two root children. No retained birth is claimed.
public export
0 l3r10OriginalBirthAccounting : (side : Bool) ->
  {child, parent : Nat} -> {component : Component Void (const Unit) Unit Void} ->
  (occurred : LocatedGeneratedRegistration child parent component (DPair.fst (DPair.snd (l3r7FixtureReach side)))) ->
  Elem (registrationGeneration occurred)
    [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4]
l3r10OriginalBirthAccounting side {child} {parent} {component} occurred =
  l3r10ConsumeSiteLaw {start = 0}
    (l3r10CheckedWordSite (DPair.snd (DPair.snd (l3r7FixtureReach side)))
      (registrationOrdinal occurred) (OInsert child (ChildOf parent) component)
      (rawClosingActionAtLocated Nat Void Unit Void (const Unit)
        (DPair.fst (DPair.snd (l3r7FixtureReach side))) (OInsert child (ChildOf parent) component)
        (generatedRegistrationActionOccurrence occurred))) (laws side) Refl
  where
    0 reject : {a : Type} -> False = True -> a
    reject Refl impossible

    0 laws : (side : Bool) -> L3R10WordSiteLaws
      (\site, op => isGeneratedRegistrationAction op = True ->
        Elem (MkRegistrationGeneration (actionOwner op) site)
          [MkRegistrationGeneration 3 8, MkRegistrationGeneration 1 2, MkRegistrationGeneration 2 4])
      0 (l3r7FixtureWord side)
    laws False =
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext (\_ => There Here) $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext (\_ => There (There Here)) $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext (\_ => Here) $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsEnd
    laws True =
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext (\_ => There Here) $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext (\_ => There (There Here)) $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext (\_ => Here) $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsNext reject $
      L3R10WordLawsEnd
