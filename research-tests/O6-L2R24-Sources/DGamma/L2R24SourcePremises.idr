module DGamma.L2R24SourcePremises

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6FrontNormal
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R10OrdinalData
import DGamma.L2R11WordInventory
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrail
import DGamma.L2R19PrefixFixtures
import DGamma.L2R19Root5Passage
import DGamma.L2R22SelectedObservations
import DGamma.L2R23SelectedPhase
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R11ClassifierSquare
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import Prelude.Num
import Decidable.Equality.Core
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Validity at the actual seeded initial state of the T22 frontier.
export
0 frontierInitialValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (anchorState 0) = True
frontierInitialValid = Refl

||| The old front-normal test on the actual source, not a target premise.
export
0 frontierFront : FrontNormal Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced)
frontierFront = MkFrontNormal True Refl Refl

||| Child Retires/Removes do not count as retirement of the forced roots.
export
0 frontierNeverRetired : ForcedRootNeverRetired Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced)
frontierNeverRetired = MkForcedRootNeverRetired True Refl Refl

||| This is the complete structural phase family for the source word.
export
0 frontierAllPhases : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (snd root5Advanced))) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) (catalogOrdinal entry)) ->
  ForcedRootPhase Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) entry
frontierAllPhases = snd root5AllPhasesFromPrefix

||| Every real insertion shown by the native trace has its unique absolute
||| slot. The four names preinstalled in the registry are not trace births.
export
0 frontierBirthPosition : (selected, slot : Nat) ->
  (0 observed : rawInsertionNameAt Nat Bool Unit String (\key => Unit) slot (fst root5Advanced) = Just selected) ->
  slot = (if selected == 4 then 6 else 7)
frontierBirthPosition selected Z observed = case observed of Refl impossible
frontierBirthPosition selected (S Z) observed = case observed of Refl impossible
frontierBirthPosition selected (S (S Z)) observed = case observed of Refl impossible
frontierBirthPosition selected (S (S (S Z))) observed = case observed of Refl impossible
frontierBirthPosition selected (S (S (S (S Z)))) observed = case observed of Refl impossible
frontierBirthPosition selected (S (S (S (S (S Z))))) observed = case observed of Refl impossible
frontierBirthPosition selected (S (S (S (S (S (S Z)))))) observed = case observed of Refl => Refl
frontierBirthPosition selected (S (S (S (S (S (S (S Z))))))) observed = case observed of Refl => Refl
frontierBirthPosition selected (S (S (S (S (S (S (S (S Z)))))))) observed = case observed of Refl impossible
frontierBirthPosition selected (S (S (S (S (S (S (S (S (S later))))))))) observed = case observed of Refl impossible

||| The selected catalog entry is a real Root4 insertion at physical 6.
export
0 frontierRoot4Member : Elem (MkRootCatalogEntry 6 4 (anchorComponent True)) (scanRootCatalog 0 (snd root5Advanced))
frontierRoot4Member = Here

||| Root4 is key-forced, rather than only later than a different seed.
export
0 frontierRoot4Forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) 6
frontierRoot4Forced = KeyForces {ordinal = 6} Here Refl

||| The positive input measures the actual A8-derived physical distance.
export
0 frontierRoot4Positive : LT 0 (rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) 6)
frontierRoot4Positive = LTESucc LTEZero

||| No catalog member precedes physical slot 6; the old universal premise
||| is therefore discharged, not assumed or limited to one selected earlier root.
export
0 frontierEarlierPlaced : (entry : RootCatalogEntry Nat Bool Unit String (\key => Unit)) ->
  (0 member : Elem entry (scanRootCatalog 0 (snd root5Advanced))) ->
  (0 earlier : LT (catalogOrdinal entry) 6) ->
  (0 forced : ForcedOnTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) (catalogOrdinal entry)) ->
  rootDistance (fst fixtureDictionaries) (snd fixtureDictionaries) (snd root5Advanced) (catalogOrdinal entry) = 0
frontierEarlierPlaced _ Here earlier forced = absurd (succNotLTEpred earlier)
frontierEarlierPlaced _ (There Here) earlier forced = absurd (succNotLTEpred (lteSuccLeft earlier))
frontierEarlierPlaced entry (There (There later)) earlier forced = absurd later

||| Sparse positional inversion: return the two possible physical birth
||| coordinates with their read names. No proof-dependent conditional is used.
export
0 frontierBirthChoices : (selected, slot : Nat) ->
  (0 observed : rawInsertionNameAt Nat Bool Unit String (\key => Unit) slot (fst root5Advanced) = Just selected) ->
  Either (slot = 6, selected = 4) (slot = 7, selected = 5)
frontierBirthChoices selected Z observed = case observed of Refl impossible
frontierBirthChoices selected (S Z) observed = case observed of Refl impossible
frontierBirthChoices selected (S (S Z)) observed = case observed of Refl impossible
frontierBirthChoices selected (S (S (S Z))) observed = case observed of Refl impossible
frontierBirthChoices selected (S (S (S (S Z)))) observed = case observed of Refl impossible
frontierBirthChoices selected (S (S (S (S (S Z))))) observed = case observed of Refl impossible
frontierBirthChoices selected (S (S (S (S (S (S Z)))))) observed = case observed of Refl => Left (Refl, Refl)
frontierBirthChoices selected (S (S (S (S (S (S (S Z))))))) observed = case observed of Refl => Right (Refl, Refl)
frontierBirthChoices selected (S (S (S (S (S (S (S (S Z)))))))) observed = case observed of Refl impossible
frontierBirthChoices selected (S (S (S (S (S (S (S (S (S later))))))))) observed = case observed of Refl impossible

||| L2R10 uniqueness follows by disjoint actual name cases, not by
||| equating two eliminations of proofs or two functions on registrations.
export
0 frontierUnique : UniqueRawNameInsertions Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (fst root5Advanced)
frontierUnique = MkUniqueRawNameInsertions
  {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
  {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries}
  {initial = anchorState 0} {finalState = root5EarlyState True} {trace = fst root5Advanced}
  (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    uniqueSlots selected (locatedActionOrdinal left) (locatedActionOrdinal right)
      (frontierBirthChoices selected (locatedActionOrdinal left)
        (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) (fst root5Advanced) selected leftParent leftComponent left))
      (frontierBirthChoices selected (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) (fst root5Advanced) selected rightParent rightComponent right)))
  where
    0 uniqueSlots : (selected, x, y : Nat) ->
      (0 opt1 : Either (x = 6, selected = 4) (x = 7, selected = 5)) ->
      (0 opt2 : Either (y = 6, selected = 4) (y = 7, selected = 5)) -> x = y
    uniqueSlots _ _ _ (Left (a, _)) (Left (b, _)) = trans a (sym b)
    uniqueSlots _ _ _ (Right (a, _)) (Right (b, _)) = trans a (sym b)
    uniqueSlots _ _ _ (Left (_, a)) (Right (_, b)) = absurd (trans (sym a) b)
    uniqueSlots _ _ _ (Right (_, a)) (Left (_, b)) = absurd (trans (sym a) b)
