module DGamma.L2R26RawUnique

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R26RawSource
import DGamma.L2R24SourcePremises
import DGamma.CP4RuntimeBindings
import DGamma.Effects
import DGamma.L2R7Classifier
import DGamma.L2R24CompactFront
import DGamma.L2R26WordBirth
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
import DGamma.L2R19PrefixPhases
import DGamma.L2R10PhaseScan
import DGamma.L2R9OrdinalScan
import Data.Fin
import Data.List.Quantifiers
import DGamma.L2R25AnchorInitialization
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

export
0 checkedRawBirthSlot : (selected, slot : Nat) ->
  (0 actual : rawInsertionNameAt Nat Bool Unit String (\key => Unit) slot checkedWholeRawTrace = Just selected) ->
  slot = initializerBirthSlot selected
checkedRawBirthSlot selected Z actual = case actual of Refl => Refl
checkedRawBirthSlot selected (S Z) actual = case actual of Refl => Refl
checkedRawBirthSlot selected (S (S Z)) actual = case actual of Refl => Refl
checkedRawBirthSlot selected (S (S (S Z))) actual = case actual of Refl => Refl
checkedRawBirthSlot selected (S (S (S (S old)))) actual = case frontierBirthChoices selected old actual of
  Left (ordinal, actor) => rewrite ordinal in rewrite actor in Refl
  Right (ordinal, actor) => rewrite ordinal in rewrite actor in Refl

||| All six births on the actual augmented *raw* trace, including the
||| four initializer names. No guarded Boolean or assumed duplicate check.
export
0 checkedRawUniqueBirths : UniqueRawNameInsertions Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) checkedWholeRawTrace
checkedRawUniqueBirths = MkUniqueRawNameInsertions
  (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (checkedRawBirthSlot selected (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) checkedWholeRawTrace selected leftParent leftComponent left))
      (sym (checkedRawBirthSlot selected (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) checkedWholeRawTrace selected rightParent rightComponent right))))

||| Adding the old nine checked actions cannot retroactively license the
||| first child birth in this particular augmented raw trace.
export
0 checkedRawNotDisciplined : (protocol : RegistrationProtocol Bool (\key => Unit) Unit String) ->
  Not (RegistrationDiscipline protocol (fst fixtureDictionaries) checkedWholeRawTrace)
checkedRawNotDisciplined protocol
  (RegistrationDisciplineStep _ _ _ (RegistrationDisciplineStep _ _ (license, _) _)) = firstLiteralChildUnlicensed protocol license
