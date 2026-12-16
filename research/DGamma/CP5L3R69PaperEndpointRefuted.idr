module DGamma.CP5L3R69PaperEndpointRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

-- Paper Def. 47 (1315–1325): the root's sole iteration registers the fixed
-- plugin; its inverse retires that plugin. The host spells out these two
-- registry edits immediately before L-Finish and L-Unload, respectively.
-- Neither of these edits is a separate orchestrator input to the paper trace
-- (compare the distinction at 2362–2363).
--
-- Use a catalog containing just the registrar and the plugin. No component
-- provides True, so the plugin can never begin; its empty program denotes
-- the identity, with identity inverse and no continuation. Its monoid is
-- therefore {id}. This gives both clauses of Def. 60 (1865–1880): all the
-- registrar's maps commute with id, its yields are unchanged through id,
-- and the plugin's trivial yield is constant. Def. 69 (2214–2215) holds:
-- the registrar provides the empty set and the plugin never finishes.
--
-- This refutes the exact original-endpoint reading of Thm. 73(2) (2306–2307,
-- 2351–2365) with Def. 53's control equality (1662–1672). It does not refute
-- comparing the *canonical* tapes or a quotient that discards ghost entries:
-- the plugin is vestigial by Lemma 57 (1783–1793).

public export
PaperState : Type
PaperState = SystemState Nat Bool (const Unit) Unit Void

public export
PaperAction : Type
PaperAction = Action Nat Bool (const Unit) Unit Void

public export
paperEmpty : PaperState
paperEmpty = MkSystemState () emptyContext

public export
plugin : Component Bool (const Unit) Unit Void
plugin = MkComponent (MkCoeffectSpec [True] (UniqueCons uninhabited UniqueNil))
  (MkCoeffectSpec [False] (UniqueCons uninhabited UniqueNil)) []

public export
registrar : Component Bool (const Unit) Unit Void
registrar = MkComponent emptySpec emptySpec [yield]
  where
    yield : StepEffect Bool (const Unit) Unit Void [] emptySpec
    yield = MkStepEffect (Just 0) (\NoDepValues, before => Right (before, id))
      (\NoDepValues, before, after, inverse, returned, canonical =>
        replace {p = \outcome => case outcome of
          Left _ => Unit
          Right (next, undo) => undo (normalizeLocal emptySpec next) = before}
          returned canonical)

data PaperMove : Type where
  External : PaperAction -> PaperMove
  BeginRoot : PaperMove
  FinishAndRegister : PaperMove
  LeaveRoot : PaperMove
  UnloadAndRetire : PaperMove

expand : PaperMove -> List PaperAction
expand (External action) = [action]
expand BeginRoot = [LBegin 0]
expand FinishAndRegister = [OInsert 1 (ChildOf 0) plugin, LAdvance 0]
expand LeaveRoot = [LLeave 0]
expand UnloadAndRetire = [ORetire 1, LUnload 0]

inputs : List PaperMove -> List PaperAction
inputs [] = []
inputs (External action :: rest) = action :: inputs rest
inputs (_ :: rest) = inputs rest

shortSteps : List PaperMove
shortSteps = [External (OInsert 0 Root registrar), External (ORetire 0)]

longSteps : List PaperMove
longSteps = [External (OInsert 0 Root registrar), BeginRoot, FinishAndRegister,
  External (ORetire 0), LeaveRoot, UnloadAndRetire]

public export
paperInput : List PaperAction
paperInput = [OInsert 0 Root registrar, ORetire 0]

0 samePaperInputs : (inputs longSteps = paperInput, inputs shortSteps = paperInput)
samePaperInputs = (Refl, Refl)

public export
paperLongExpansion : List PaperAction
paperLongExpansion = concatMap expand longSteps

native : (start : PaperState) -> List PaperAction ->
  Maybe (end : PaperState ** Transitions start end)
native start [] = Just (start ** NoTransitions)
native start (action :: rest) = observe (checkedApplyAction action start) Refl
  where
    observe : (result : Maybe (RuleTag, PaperState)) ->
      (0 exact : checkedApplyAction action start = result) ->
      Maybe (end : PaperState ** Transitions start end)
    observe Nothing _ = Nothing
    observe (Just (tag, middle)) exact =
      case native middle rest of
        Nothing => Nothing
        Just (end ** tail) => Just (end ** MoreTransitions
          (Fired (the (DecEq Nat) %search) (the (DecEq Bool) %search) action tag exact) tail)

accept : {0 a : Type} -> (result : Maybe a) -> (0 success : isJust result = True) -> a
accept Nothing Refl impossible
accept (Just actual) _ = actual

public export
paperShortRun : (end : PaperState ** Transitions paperEmpty end)
paperShortRun = accept (native paperEmpty (concatMap expand shortSteps)) Refl

public export
paperLongRun : (end : PaperState ** Transitions paperEmpty end)
paperLongRun = accept (native paperEmpty paperLongExpansion) Refl

public export
0 paperEndpointHealth :
  ( wellFormed (DPair.fst paperLongRun) = True
  , wellFormed (DPair.fst paperShortRun) = True
  , quiet (DPair.fst paperLongRun) = True
  , quiet (DPair.fst paperShortRun) = True
  , noFailedFibers (DPair.fst paperLongRun) = True
  , noFailedFibers (DPair.fst paperShortRun) = True )
paperEndpointHealth = (Refl, Refl, Refl, Refl, Refl, Refl)

||| Def. 53 (eq. 53) retains domain under any Lemma 56 bijection. The
||| child exists on the long schedule; the only possible present peer on
||| the short schedule is a root, not a child, even if roots can be renamed.
public export
0 paperEndpointRefuted : (raw : NameBijection Nat) ->
  SystemEquivalentByRenaming Nat Bool Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Bool) %search) raw
    (DPair.fst paperLongRun) (DPair.fst paperShortRun) -> Void
paperEndpointRefuted raw related = reject (renameForward raw 1) (renamedControls related 1)
  where
    0 reject : (rightName : Nat) -> MaybeFiberRelatedBy raw
      (lookupFiber {key = Bool} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst paperLongRun)))
      (lookupFiber {key = Bool} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} rightName (registry (DPair.fst paperShortRun))) -> Void
    reject Z (RenamedPresent _) impossible
    reject (S _) (RenamedPresent _) impossible

||| The difference is visible to an actual future orchestration command,
||| not just to an inspector of registry cardinality. A root at the unused
||| name 2 can claim False only on the short branch. Renaming cannot change
||| which keys are occupied. This is precisely Lemma 57(2)'s key exception.
public export
0 paperFutureInputDistinguishes :
  ( checkedApplyAction (OInsert 2 Root plugin) (DPair.fst paperLongRun) = Nothing
  , isJust (checkedApplyAction (OInsert 2 Root plugin) (DPair.fst paperShortRun)) = True )
paperFutureInputDistinguishes = (Refl, Refl)

birthNames : {0 start, end : PaperState} -> Transitions start end -> List Nat
birthNames NoTransitions = []
birthNames (MoreTransitions (Fired nameEq keyEq action tag checked) rest) = case action of
  OInsert actor _ _ => actor :: birthNames rest
  _ => birthNames rest

||| Includes the registration inside L-Finish, not just the input births.
public export
0 paperUniqueBirths :
  ( UniqueKeys (birthNames (DPair.snd paperLongRun))
  , UniqueKeys (birthNames (DPair.snd paperShortRun)) )
paperUniqueBirths =
  (UniqueCons noZero (UniqueCons uninhabited UniqueNil), UniqueCons uninhabited UniqueNil)
  where
    0 noZero : Elem (the Nat 0) [1] -> Void
    noZero Here impossible
    noZero (There later) = uninhabited later

-- A second paper obstruction, independent of comparing original vestiges:
-- the registrar's episode stays OPEN. Its child C is explicitly retired and
-- removed while inactive, then an external root P reserves C's former key.
-- P is also retired, but not removed, so it still reserves the key. Neither
-- endpoint entry is a withdrawn birth.
-- Def. 47's inverse for C is not run anywhere in this trace.

public export
paperOpenExpansion : List PaperAction
paperOpenExpansion =
  [ OInsert 0 Root registrar, LBegin 0, OInsert 1 (ChildOf 0) plugin, LAdvance 0,
    ORetire 1, ORemove 1, OInsert 2 Root plugin, ORetire 2 ]

public export
paperOpenRun : (end : PaperState ** Transitions paperEmpty end)
paperOpenRun = accept (native paperEmpty paperOpenExpansion) Refl

public export
0 paperOpenHealth :
  ( wellFormed (DPair.fst paperOpenRun) = True
  , quiet (DPair.fst paperOpenRun) = True
  , noFailedFibers (DPair.fst paperOpenRun) = True
  , isSupported 0 (DPair.fst paperOpenRun) = True
  , isSupported 2 (DPair.fst paperOpenRun) = False
  , UniqueKeys (birthNames (DPair.snd paperOpenRun)) )
paperOpenHealth = (Refl, Refl, Refl, Refl, Refl, UniqueCons noZero (UniqueCons noOne (UniqueCons uninhabited UniqueNil)))
  where
    0 noZero : Elem (the Nat 0) [1, 2] -> Void
    noZero (There (There later)) = uninhabited later

    0 noOne : Elem (the Nat 1) [2] -> Void
    noOne (There later) = uninhabited later

rootFrontRun : (end : PaperState ** Transitions paperEmpty end)
rootFrontRun = accept (native paperEmpty
  [OInsert 0 Root registrar, OInsert 2 Root plugin, ORetire 2, LBegin 0]) Refl

||| Theorem 73(1), lines 2303–2305: moving orchestration on roots before all
||| lifecycle steps forces this cut before the open registrar can finish.
||| No operations on C can run before its birth. Even if its O-Retire and
||| O-Remove are simply dropped, P is still resident at the cut, so every
||| possible name for C fails O-Insert's disjoint-provision premise (1281).
||| A Lemma 56 renaming substitutes names, not the reserved provision key.
public export
0 paperRootFrontRegistrationBlocked : (candidate : Nat) ->
  checkedApplyAction (OInsert candidate (ChildOf 0) plugin) (DPair.fst rootFrontRun) = Nothing
paperRootFrontRegistrationBlocked candidate = Refl
