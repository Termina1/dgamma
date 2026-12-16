module DGamma.CP5L3R33ActualChildDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15DisciplineCons
import DGamma.CP5L3R15NonBirth
import DGamma.CP5L3R15PlainTailDiscipline
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21BirthYield
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33LeftRecoveries
import DGamma.CP5L3R33NoParentRecovery
import DGamma.CP5L3R33RecoveryWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| At the actual R21 tag-2 birth, build just the checked child-cut
||| discipline. No claim about earlier root prefix discipline is used here.
public export
0 l3r33ActualChildDiscipline : RegistrationDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search)
  (cutTape (DPair.fst (DPair.snd (l3r21BirthCut True))))
l3r33ActualChildDiscipline = finishBirth (DPair.fst (DPair.snd (l3r21BirthCut True)))
  (l3r21BirthYield True) (snd l3r33LeftRecoveries)
  where
    0 absent : (n : Nat) -> Not (Elem (Just (the Nat 0)) (replicate n Nothing))
    absent 0 member = uninhabited member
    absent (S _) Here impossible
    absent (S n) (There later) = absent n later

    0 finishBirth : {end : SystemState Nat Void (const Unit) Unit Void} ->
      (born : L3R15Cursor (the (DecEq Nat) %search) (the (DecEq Void) %search)
        [OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, LBegin 2, LAdvance 2] end) ->
      ParentRegistrationYield l3r14CrossedProtocol (the (DecEq Nat) %search) 0 (l3r7FixtureComponent 3) (cutState born) ->
      (0 readback : l3r33RecoveryWord (cutTape (l3r15PopCursor born)) = [Nothing, Nothing, Nothing, Nothing]) ->
      RegistrationDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search) (cutTape born)
    finishBirth born yielded readback = l3r15DisciplineCons l3r14CrossedProtocol born
      (yielded, ParentDoesNotRecover (l3r33NoParentRecovery 0 (cutTape (l3r15PopCursor born))
        (\seen => absent 4 (replace {p = Elem (Just 0)} readback seen))))
      (l3r15PlainTailDiscipline l3r14CrossedProtocol (cutWord (l3r15PopCursor born))
        [PlainAdvance, PlainAdvance, PlainBegin, PlainAdvance])
