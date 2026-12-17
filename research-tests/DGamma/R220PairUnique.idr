module DGamma.R220PairUnique

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5L3R10ConsumeSiteLaw
import DGamma.CP5L3R10WordSite
import DGamma.CP5L3R10WordSiteLaws
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220NormalFormTape
import DGamma.Section3Example
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 insertionLabel : PairAction -> Maybe Nat
insertionLabel (OInsert n _ _) = Just n
insertionLabel _ = Nothing

0 insertionWord : {0 first, end : PairState} -> Transitions first end -> List (Maybe Nat)
insertionWord NoTransitions = []
insertionWord (MoreTransitions (Fired _ _ action _ _) rest) = insertionLabel action :: insertionWord rest

0 insertionWordOfCanonical : {0 first, end : PairState} -> {0 tape : Transitions first end} -> {0 actions : List PairAction} ->
  CanonicalWord pairNames pairKeys actions tape -> insertionWord tape = map insertionLabel actions
insertionWordOfCanonical WordEnd = Refl
insertionWordOfCanonical (WordStep action _ _ _ tail) = cong (insertionLabel action ::) (insertionWordOfCanonical tail)

0 insertionWordSite : {0 first, end : PairState} -> (tape : Transitions first end) ->
  (slot, actor : Nat) -> rawInsertionNameAt Nat ToyKey ToyRuntime String ToyValue slot tape = Just actor ->
  L3R10WordSite slot (insertionWord tape) (Just actor)
insertionWordSite NoTransitions slot actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (OInsert name _ _) _ _) rest) 0 actor found =
  replace {p = L3R10WordSite 0 (Just name :: insertionWord rest)} found L3R10WordHead
insertionWordSite (MoreTransitions (Fired _ _ (ORetire _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (ORemove _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (LBegin _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (LAdvance _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (LDivert _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (LLeave _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ (LUnload _) _ _) rest) 0 actor Refl impossible
insertionWordSite (MoreTransitions (Fired _ _ action _ _) rest) (S slot) actor found =
  L3R10WordTail (insertionWordSite rest slot actor found)

0 birthLaw : (Nat -> Maybe Nat) -> Nat -> Maybe Nat -> Type
birthLaw ordinal site Nothing = Unit
birthLaw ordinal site (Just actor) = ordinal actor = Just site

0 pairUniqueBySites : {0 first, end : PairState} -> (tape : Transitions first end) ->
  (ordinal : Nat -> Maybe Nat) -> L3R10WordSiteLaws (birthLaw ordinal) 0 (insertionWord tape) ->
  UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys tape
pairUniqueBySites tape ordinal laws = MkUniqueRawNameInsertions
  (\n, lp, rp, lc, rc, left, right => justInjective (trans (sym (at n lp lc left)) (at n rp rc right)))
  where
    0 at : (n : Nat) -> (parent : Parent Nat) -> (component : Component ToyKey ToyValue ToyRuntime String) ->
      (birth : LocatedActionOccurrence (OInsert n parent component) tape) ->
      ordinal n = Just (locatedActionOrdinal birth)
    at n parent component birth = l3r10ConsumeSiteLaw {start = 0}
      (insertionWordSite tape (locatedActionOrdinal birth) n
        (rawInsertionNameAtLocated Nat ToyKey ToyRuntime String ToyValue tape n parent component birth)) laws

0 birthSlotAB : Nat -> Maybe Nat
birthSlotAB 4 = Just 0
birthSlotAB 0 = Just 1
birthSlotAB 5 = Just 3
birthSlotAB 6 = Just 7
birthSlotAB 1 = Just 11
birthSlotAB 2 = Just 15
birthSlotAB _ = Nothing

0 birthSlotBA : Nat -> Maybe Nat
birthSlotBA 5 = Just 11
birthSlotBA 1 = Just 3
birthSlotBA actor = birthSlotAB actor

||| Both actual words have the same *pattern* of occupied birth positions.
||| The values at positions 3 and 11 differ, and each side is checked
||| against its own raw-name coordinate function.
0 birthWordLaws : (side : Bool) -> L3R10WordSiteLaws
  (birthLaw (if side then birthSlotBA else birthSlotAB)) 0
  (if side then insertionWord pairBA else insertionWord pairAB)
birthWordLaws False =
  L3R10WordLawsNext Refl $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd
birthWordLaws True =
  L3R10WordLawsNext Refl $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
  L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd

export
0 pairUniqueAB : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys pairAB
pairUniqueAB = pairUniqueBySites pairAB birthSlotAB (birthWordLaws False)

export
0 pairUniqueBA : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys pairBA
pairUniqueBA = pairUniqueBySites pairBA birthSlotBA (birthWordLaws True)

0 birthSlotNormal : Nat -> Maybe Nat
birthSlotNormal 4 = Just 0
birthSlotNormal 0 = Just 1
birthSlotNormal 6 = Just 2
birthSlotNormal 2 = Just 5
birthSlotNormal 5 = Just 9
birthSlotNormal 1 = Just 14
birthSlotNormal _ = Nothing

export
0 pairUniqueNormal : UniqueRawNameInsertions Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys
  (licensedTrace licensedPairNormalPlan)
pairUniqueNormal = pairUniqueBySites (licensedTrace licensedPairNormalPlan) birthSlotNormal
  (replace {p = L3R10WordSiteLaws (birthLaw birthSlotNormal) 0} (sym (insertionWordOfCanonical licensedPairPlanWord))
  (L3R10WordLawsNext Refl $ L3R10WordLawsNext Refl $ L3R10WordLawsNext Refl $
   L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
   L3R10WordLawsNext () $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () $
   L3R10WordLawsNext () $ L3R10WordLawsNext Refl $ L3R10WordLawsNext () $ L3R10WordLawsNext () $ L3R10WordLawsNext () L3R10WordLawsEnd))
