module DGamma.CP5NativeConfluenceReorderedDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStableObserved
import DGamma.CP5L3R7NoKeyTransformationsTotal
import DGamma.CP5L3R14OutputCertificate
import DGamma.CP5L3R14OutputsCommute
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14YieldEvidence
import DGamma.CP5L3R14YieldFromObserved
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15CursorTag
import DGamma.CP5L3R15DisciplineCons
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R15RetireLater
import DGamma.CP5L3R15RetireNow
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5NativeConfluenceReorderedTape
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 skipCursor : (n : Nat) -> {0 word : List ForestAction} -> {0 end : ForestState} ->
  L3R15Cursor forestNames forestKeys word end -> L3R15Cursor forestNames forestKeys (drop n word) end
skipCursor Z cursor = cursor
skipCursor (S n) {word = []} cursor = cursor
skipCursor (S n) {word = _ :: _} cursor = skipCursor n (l3r15PopCursor cursor)

0 cursorAt : (side : Bool) -> (site : Nat) ->
  L3R15Cursor forestNames forestKeys (drop site (reorderedWord side)) (reorderedFinal side)
cursorAt side site = skipCursor site (MkL3R15Cursor forestEmpty (reorderedTrace side) (reorderedLabels side))

0 rootYield : (side : Bool) -> ParentRegistrationYield forestProtocol forestNames 0
  forestMiddle (cutState (cursorAt side 3))
rootYield side = l3r14YieldFromObserved forestProtocol forestNames 0 forestMiddle
  (cutState (cursorAt side 3)) (Just running) (found side)
  (Here, (0 ** Refl), (1 ** Refl), (0 ** (Refl, Refl)))
  where
    running : Fiber Nat Void (const Unit) Unit Void
    running = MkFiber forestShort Root False emptyOwned (Reloading (componentProgram forestShort) id EmptyView)

    0 found : (s : Bool) -> lookupFiber @{forestNames} 0 (registry (cutState (cursorAt s 3))) = Just running
    found False = Refl
    found True = Refl

0 middleYield : (side : Bool) -> ParentRegistrationYield forestProtocol forestNames 2
  forestLeaf (cutState (cursorAt side 6))
middleYield side = l3r14YieldFromObserved forestProtocol forestNames 2 forestLeaf
  (cutState (cursorAt side 6)) (Just running) (found side)
  (Here, (1 ** Refl), (2 ** Refl), (1 ** (Refl, Refl)))
  where
    running : Fiber Nat Void (const Unit) Unit Void
    running = MkFiber forestMiddle (ChildOf 0) False emptyOwned (Reloading (componentProgram forestMiddle) id EmptyView)

    0 found : (s : Bool) -> lookupFiber @{forestNames} 2 (registry (cutState (cursorAt s 6))) = Just running
    found False = Refl
    found True = Refl

0 rootIter : (side : Bool) -> l3r15CursorTag (cursorAt side 4) = LIterTag
rootIter False = Refl
rootIter True = Refl

0 middleFinish : (side : Bool) -> l3r15CursorTag (cursorAt side 7) = LFinishTag
middleFinish False = Refl
middleFinish True = Refl

0 middleRetired : (side : Bool) -> ChildRetiresBeforeRecovery 0 2 (cutTape (cursorAt side 4))
middleRetired side =
  l3r15RetireLater 0 2 (cursorAt side 4) (rewrite rootIter side in Refl) $
  l3r15RetireLater 0 2 (cursorAt side 5) Refl $
  l3r15RetireLater 0 2 (cursorAt side 6) Refl $
  l3r15RetireLater 0 2 (cursorAt side 7) (rewrite middleFinish side in Refl) $
  l3r15RetireLater 0 2 (cursorAt side 8) Refl $
  l3r15RetireNow 0 2 (cursorAt side 9)

0 leafRetired : (side : Bool) -> ChildRetiresBeforeRecovery 2 3 (cutTape (cursorAt side 7))
leafRetired side =
  l3r15RetireLater 2 3 (cursorAt side 7) (rewrite middleFinish side in Refl) $
  l3r15RetireNow 2 3 (cursorAt side 8)

0 disciplineEnd : {0 end : ForestState} -> (c : L3R15Cursor forestNames forestKeys [] end) ->
  RegistrationDiscipline forestProtocol forestNames (cutTape c)
disciplineEnd (MkL3R15Cursor _ _ L3R7CheckedEnd) = RegistrationDisciplineEnd

0 disciplineTail : (side : Bool) -> {0 end : ForestState} ->
  (c : L3R15Cursor forestNames forestKeys (drop 13 (reorderedWord side)) end) ->
  RegistrationDiscipline forestProtocol forestNames (cutTape c)
disciplineTail False c =
  l3r15DisciplineCons forestProtocol c () $
  l3r15DisciplineCons forestProtocol (l3r15PopCursor c) () $
  l3r15DisciplineCons forestProtocol (l3r15PopCursor (l3r15PopCursor c)) () $
  disciplineEnd (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor c)))
disciplineTail True c =
  l3r15DisciplineCons forestProtocol c () $
  l3r15DisciplineCons forestProtocol (l3r15PopCursor c) () $
  l3r15DisciplineCons forestProtocol (l3r15PopCursor (l3r15PopCursor c)) () $
  disciplineEnd (l3r15PopCursor (l3r15PopCursor (l3r15PopCursor c)))

export
0 reorderedDiscipline : (side : Bool) -> RegistrationDiscipline forestProtocol forestNames (reorderedTrace side)
reorderedDiscipline side =
  l3r15DisciplineCons forestProtocol (cursorAt side 0) (0 ** Refl) $
  l3r15DisciplineCons forestProtocol (cursorAt side 1) (0 ** Refl) $
  l3r15DisciplineCons forestProtocol (cursorAt side 2) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 3)
    (rootYield side, ChildRetiredBeforeParent (middleRetired side)) $
  l3r15DisciplineCons forestProtocol (cursorAt side 4) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 5) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 6)
    (middleYield side, ChildRetiredBeforeParent (leafRetired side)) $
  l3r15DisciplineCons forestProtocol (cursorAt side 7) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 8) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 9) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 10) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 11) () $
  l3r15DisciplineCons forestProtocol (cursorAt side 12) () $
  disciplineTail side (cursorAt side 13)

||| The actual tapes contain iteration, inverse and insertion/reset
||| transformations. In this host
||| every generator has an output and all outputs have the same Unit
||| ambient and empty ordered tables. The same observation gives stability.
export
0 reorderedIndependent : (side : Bool) ->
  TraceIndependent Nat Void Unit Void (const Unit) forestKeys (reorderedTrace side)
reorderedIndependent side = MkTraceIndependent
  (\_, _, _, l, r => l3r14OutputsCommute forestKeys
    (runTraceEffectTransformation l) (runTraceEffectTransformation r) (output l) (output r))
  (\_, _, _, stage, other, origin => case output other origin of
    (after ** (observed, _)) => l3r7NoKeyStableObserved forestKeys stage
      (runTraceEffectTransformation other) origin (Just after) observed)
  where
    0 output : {actor : Nat} ->
      (transform : TraceEffectTransformation Nat Void Unit Void (const Unit) actor (reorderedTrace side)) ->
      L3R14OutputCertificate forestKeys (runTraceEffectTransformation transform)
    output transform origin = case l3r7NoKeyTransformationsTotal transform origin of
      (after ** observed) => (after ** (observed, l3r7NoKeyEffectsEqual forestKeys after origin))
