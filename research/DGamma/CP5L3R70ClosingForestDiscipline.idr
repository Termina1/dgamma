module DGamma.CP5L3R70ClosingForestDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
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
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 skipForestCursor : (n : Nat) -> {0 word : List ForestAction} -> {0 end : ForestState} ->
  L3R15Cursor forestNames forestKeys word end -> L3R15Cursor forestNames forestKeys (drop n word) end
skipForestCursor Z cursor = cursor
skipForestCursor (S n) {word = []} cursor = cursor
skipForestCursor (S n) {word = _ :: _} cursor = skipForestCursor n (l3r15PopCursor cursor)

0 forestCursor : (side : Bool) -> (site : Nat) ->
  L3R15Cursor forestNames forestKeys (drop site (forestWord side)) (forestFinal side)
forestCursor side site = skipForestCursor site (MkL3R15Cursor forestEmpty (forestTrace side) (forestLabels side))

0 forestRootYield : (side : Bool) -> ParentRegistrationYield forestProtocol forestNames (forestRoot side)
  forestMiddle (cutState (forestCursor side 3))
forestRootYield False = l3r14YieldFromObserved forestProtocol forestNames 0 forestMiddle
  (cutState (forestCursor False 3))
  (Just (MkFiber forestShort Root False emptyOwned (Reloading (componentProgram forestShort) id EmptyView)))
  Refl (Here, (0 ** Refl), (1 ** Refl), (0 ** (Refl, Refl)))
forestRootYield True = l3r14YieldFromObserved forestProtocol forestNames 1 forestMiddle
  (cutState (forestCursor True 3))
  (Just (MkFiber forestLong Root False emptyOwned (Reloading (componentProgram forestLong) id EmptyView)))
  Refl (Here, (0 ** Refl), (1 ** Refl), (0 ** (Refl, Refl)))

0 forestLeafYield : (side : Bool) -> ParentRegistrationYield forestProtocol forestNames 2
  forestLeaf (cutState (forestCursor side 6))
forestLeafYield side = l3r14YieldFromObserved forestProtocol forestNames 2 forestLeaf
  (cutState (forestCursor side 6))
  (Just (MkFiber forestMiddle (ChildOf (forestRoot side)) False emptyOwned
    (Reloading (componentProgram forestMiddle) id EmptyView)))
  (observed side) (Here, (1 ** Refl), (2 ** Refl), (1 ** (Refl, Refl)))
  where
    0 observed : (s : Bool) -> lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{forestNames} 2 (registry (cutState (forestCursor s 6))) =
      Just (MkFiber forestMiddle (ChildOf (forestRoot s)) False emptyOwned
        (Reloading (componentProgram forestMiddle) id EmptyView))
    observed False = Refl
    observed True = Refl

0 forestRootIter : (side : Bool) -> l3r15CursorTag (forestCursor side 4) = LIterTag
forestRootIter False = Refl
forestRootIter True = Refl

0 forestMiddleFinish : (side : Bool) -> l3r15CursorTag (forestCursor side 7) = LFinishTag
forestMiddleFinish False = Refl
forestMiddleFinish True = Refl

0 forestMiddleRetired : (side : Bool) -> ChildRetiresBeforeRecovery (forestRoot side) 2 (cutTape (forestCursor side 4))
forestMiddleRetired side =
  l3r15RetireLater (forestRoot side) 2 (forestCursor side 4) (rewrite forestRootIter side in Refl) $
  l3r15RetireLater (forestRoot side) 2 (forestCursor side 5) Refl $
  l3r15RetireLater (forestRoot side) 2 (forestCursor side 6) Refl $
  l3r15RetireLater (forestRoot side) 2 (forestCursor side 7) (rewrite forestMiddleFinish side in Refl) $
  l3r15RetireLater (forestRoot side) 2 (forestCursor side 8) Refl $
  l3r15RetireNow (forestRoot side) 2 (forestCursor side 9)

0 forestLeafRetired : (side : Bool) -> ChildRetiresBeforeRecovery 2 3 (cutTape (forestCursor side 7))
forestLeafRetired side =
  l3r15RetireLater 2 3 (forestCursor side 7) (rewrite forestMiddleFinish side in Refl) $
  l3r15RetireNow 2 3 (forestCursor side 8)

0 forestDisciplineEnd : {end : ForestState} ->
  (cursor : L3R15Cursor forestNames forestKeys [] end) ->
  RegistrationDiscipline forestProtocol forestNames (cutTape cursor)
forestDisciplineEnd (MkL3R15Cursor _ _ L3R7CheckedEnd) = RegistrationDisciplineEnd

0 forestDisciplineTail : (side : Bool) -> RegistrationDiscipline forestProtocol forestNames (cutTape (forestCursor side 7))
forestDisciplineTail side =
  l3r15DisciplineCons forestProtocol (forestCursor side 7) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 8) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 9) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 10) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 11) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 12) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 13) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 14) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 15) () $
  forestDisciplineEnd (forestCursor side 16)

||| Both nested registrations are licensed by the actual next iterator of
||| their parent, and retire before that parent's first recovery boundary.
export
0 forestDiscipline : (side : Bool) -> RegistrationDiscipline forestProtocol forestNames (forestTrace side)
forestDiscipline side =
  l3r15DisciplineCons forestProtocol (forestCursor side 0) (0 ** Refl) $
  l3r15DisciplineCons forestProtocol (forestCursor side 1) (0 ** Refl) $
  l3r15DisciplineCons forestProtocol (forestCursor side 2) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 3)
    (forestRootYield side, ChildRetiredBeforeParent (forestMiddleRetired side)) $
  l3r15DisciplineCons forestProtocol (forestCursor side 4) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 5) () $
  l3r15DisciplineCons forestProtocol (forestCursor side 6)
    (forestLeafYield side, ChildRetiredBeforeParent (forestLeafRetired side)) $
  forestDisciplineTail side
