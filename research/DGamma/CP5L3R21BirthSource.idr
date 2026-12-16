module DGamma.CP5L3R21BirthSource

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21ExactCut
import DGamma.CP5L3R21RetainedCursor
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read Root0's real cell at the generated birth, before either root-program
||| advance. This observation supplies the protocol consumer's exact shape.
public export
0 l3r21BirthSource : (side : Bool) ->
  lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{the (DecEq Nat) %search} 0 (registry (cutState (DPair.fst (DPair.snd (l3r21BirthCut side))))) =
  Just (MkFiber (l3r7FixtureComponent 1) Root False emptyOwned
    (Reloading (componentProgram (l3r7FixtureComponent 1)) id EmptyView))
l3r21BirthSource False = Refl
l3r21BirthSource True = Refl
