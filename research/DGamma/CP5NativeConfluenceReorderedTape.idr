module DGamma.CP5NativeConfluenceReorderedTape

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R10OrderedNativeSites
import DGamma.CP5L3R12ObservedWordSite
import DGamma.CP5L3R70ClosingForest
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| After the same prefix and both root retirements, interchange two
||| adjacent actions of distinct actors. External inputs, birth stamps,
||| and both generated retirements stay at their literal positions.
public export
reorderedWord : Bool -> List ForestAction
reorderedWord side = take 11 (forestWord False) ++ [ORetire 0, ORetire 1] ++
  (if side then [LDivert 0, LUnload 2] else [LUnload 2, LDivert 0]) ++ [LUnload 0]

public export
0 reorderedRun : (side : Bool) -> (end : ForestState ** tape : Transitions forestEmpty end **
  L3R7CheckedWord forestNames forestKeys (reorderedWord side) tape)
reorderedRun False = acceptForest (l3r7ExecuteWord forestNames forestKeys forestEmpty (reorderedWord False)) Refl
reorderedRun True = acceptForest (l3r7ExecuteWord forestNames forestKeys forestEmpty (reorderedWord True)) Refl

public export
0 reorderedFinal : Bool -> ForestState
reorderedFinal side = DPair.fst (reorderedRun side)

public export
0 reorderedTrace : (side : Bool) -> Transitions forestEmpty (reorderedFinal side)
reorderedTrace side = DPair.fst (DPair.snd (reorderedRun side))

public export
0 reorderedLabels : (side : Bool) ->
  L3R7CheckedWord forestNames forestKeys (reorderedWord side) (reorderedTrace side)
reorderedLabels side = DPair.snd (DPair.snd (reorderedRun side))

||| The physical inversion is on the checked tapes, not just on two
||| proposed lists. In both directions the later action is in the actual
||| suffix of the earlier one.
export
0 reorderedInversion :
  ((l : LocatedActionOccurrence (LUnload 2) (reorderedTrace False) **
    (locatedActionOrdinal l = 13, ActionOccurs (LDivert 0) (afterActionOccurrence l))),
   (r : LocatedActionOccurrence (LDivert 0) (reorderedTrace True) **
    (locatedActionOrdinal r = 13, ActionOccurs (LUnload 2) (afterActionOccurrence r))))
reorderedInversion =
  (l3r10OrderedNativeSites (reorderedLabels False)
      (l3r12ObservedWordSite 13 (reorderedWord False) Refl)
      (l3r12ObservedWordSite 14 (reorderedWord False) Refl) (lteReflectsLTE 14 14 Refl),
   l3r10OrderedNativeSites (reorderedLabels True)
      (l3r12ObservedWordSite 13 (reorderedWord True) Refl)
      (l3r12ObservedWordSite 14 (reorderedWord True) Refl) (lteReflectsLTE 14 14 Refl))
