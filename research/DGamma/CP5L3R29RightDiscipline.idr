module DGamma.CP5L3R29RightDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15CrossedDiscipline
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R28RightCursor
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R29RemoveWord
import DGamma.CP5L3R29SyncDiscipline
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Apply lockstep transport once to the separately checked R7 True
||| original and R28's actual 21-edge tape. Only the initial states are
||| definitionally identical; the law relates the common native heads.
public export
0 l3r29RightDiscipline : RegistrationDiscipline l3r14CrossedProtocol
  (the (DecEq Nat) %search) (DPair.fst (DPair.snd l3r28RightReach))
l3r29RightDiscipline = Builtin.snd (l3r29SyncDiscipline l3r14CrossedProtocol
  (l3r7FixtureWord True) {suffix = [ORemove 3, ORemove 1]}
  (L3R29PrependRemove 3 (L3R29PrependRemove 1 L3R29EmptyRemovals))
  (l3r15FixtureCursor True) l3r28RightCursor Refl (l3r15CrossedDiscipline True))
