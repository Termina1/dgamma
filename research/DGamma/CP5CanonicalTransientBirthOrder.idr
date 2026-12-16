module DGamma.CP5CanonicalTransientBirthOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4SupportQuiescence
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5ConfluenceSortPlacement
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The physical birth word for one key. This forgets all runtime tables;
||| an inactive or retired binding still reserves its declared provisions.
public export
0 sharedBirthWord :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (shared : key) ->
  {first, last : SystemState name key value world error} ->
  Transitions first last -> List name
sharedBirthWord {name} {key} {world} {error} {value} keyEq shared =
  traceActionFold name key world error value (List name)
    (\action, later => sortSharedBirth keyEq shared action ++ later) []

export
0 sharedBirthAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (keyEq : DecEq key) -> (shared : key) ->
  {first, cut, last : SystemState name key value world error} ->
  (prior : Transitions first cut) -> (suffix : Transitions cut last) ->
  sharedBirthWord keyEq shared (appendTransitions prior suffix) =
    sharedBirthWord keyEq shared prior ++ sharedBirthWord keyEq shared suffix
sharedBirthAppend keyEq shared NoTransitions suffix = Refl
sharedBirthAppend keyEq shared (MoreTransitions step rest) suffix =
  trans (cong (sortSharedBirth keyEq shared (transitionAction step) ++) (sharedBirthAppend keyEq shared rest suffix))
    (appendAssociative (sortSharedBirth keyEq shared (transitionAction step))
      (sharedBirthWord keyEq shared rest) (sharedBirthWord keyEq shared suffix))

private
0 sharedBirthPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  {first, cut, last : SystemState name key value world error} ->
  (left : Transition first cut) -> (right : Transition cut last) ->
  AlignedTransitions name key world error value nameEq keyEq (MoreTransitions left (MoreTransitions right NoTransitions)) ->
  sortSharedBirth keyEq shared (transitionAction left) ++ sortSharedBirth keyEq shared (transitionAction right) =
    sortSharedBirth keyEq shared (transitionAction right) ++ sortSharedBirth keyEq shared (transitionAction left)
sharedBirthPair nameEq keyEq shared {first} {cut} {last} _ _
  (AlignedStep left leftTag leftRun _ (AlignedStep right rightTag rightRun _ AlignedEnd)) =
    sortAdjacentSharedBirthsCommute nameEq keyEq shared left right first cut last leftTag rightTag
      (checkedActionProjects nameEq keyEq left first cut leftTag leftRun)
      (checkedActionProjects nameEq keyEq right cut last rightTag rightRun)

private
0 sharedBirthDiamond :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  {first, cut, last : SystemState name key value world error} ->
  (left : Transition first cut) -> (right : Transition cut last) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (later : List name) ->
  sortSharedBirth keyEq shared (transitionAction left) ++ (sortSharedBirth keyEq shared (transitionAction right) ++ later) =
  sortSharedBirth keyEq shared (transitionAction (movedRight diamond)) ++
    (sortSharedBirth keyEq shared (transitionAction (movedLeft diamond)) ++ later)
sharedBirthDiamond nameEq keyEq shared left right diamond later =
  rewrite sym (movedLeftAction diamond) in rewrite sym (movedRightAction diamond) in
    trans (appendAssociative
      (sortSharedBirth keyEq shared (transitionAction (movedLeft diamond)))
      (sortSharedBirth keyEq shared (transitionAction (movedRight diamond))) later)
      (trans (cong (++ later) (sym (sharedBirthPair nameEq keyEq shared
        (movedRight diamond) (movedLeft diamond) (movedPairAligned diamond))))
        (sym (appendAssociative (sortSharedBirth keyEq shared (transitionAction (movedRight diamond)))
          (sortSharedBirth keyEq shared (transitionAction (movedLeft diamond))) later)))

private
0 sharedBirthSwap :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (shared : key) ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, first, cut, last, originalFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) -> (prior : Transitions initial first) ->
  (left : Transition first cut) -> (right : Transition cut last) ->
  (suffix : Transitions last originalFinal) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq original prior left right suffix diamond) ->
  sharedBirthWord keyEq shared original = sharedBirthWord keyEq shared (swappedTrace result)
sharedBirthSwap {name} {key} {world} {error} {value} nameEq keyEq shared original prior left right suffix diamond result =
  trans (cong (sharedBirthWord keyEq shared) (sym (originalDecomposition result)))
    (trans (sharedBirthAppend keyEq shared prior (MoreTransitions left (MoreTransitions right suffix)))
      (trans (cong (sharedBirthWord keyEq shared prior ++) bodies)
        (trans (sym (sharedBirthAppend keyEq shared prior (MoreTransitions (movedRight diamond)
          (MoreTransitions (movedLeft diamond) (replayedSuffix result)))))
          (cong (sharedBirthWord keyEq shared) (sym (swappedDecomposition result))))))
  where
    0 tails : sharedBirthWord keyEq shared suffix = sharedBirthWord keyEq shared (replayedSuffix result)
    tails = sym (sealedSuffixActionFoldSame name key world error value nameEq keyEq (List name)
      (\action, later => sortSharedBirth keyEq shared action ++ later) [] (sealedSuffixReplay result))

    0 bodies : sharedBirthWord keyEq shared (MoreTransitions left (MoreTransitions right suffix)) =
      sharedBirthWord keyEq shared (MoreTransitions (movedRight diamond)
        (MoreTransitions (movedLeft diamond) (replayedSuffix result)))
    bodies = trans (cong (\later => sortSharedBirth keyEq shared (transitionAction left) ++
      (sortSharedBirth keyEq shared (transitionAction right) ++ later)) tails)
      (sharedBirthDiamond nameEq keyEq shared left right diamond (sharedBirthWord keyEq shared (replayedSuffix result)))

||| All literal adjacent routes preserve the complete historical sequence of
||| claimants of each declared key. They cannot interchange two lifetimes of
||| a key even if those lifetimes are both over in the endpoint support graph.
export
0 sharedBirthOrderInvariant :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, leftFinal, rightFinal : SystemState name key value world error} ->
  {left : Transitions initial leftFinal} -> {right : Transitions initial rightFinal} ->
  (shared : key) -> FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq left right ->
  sharedBirthWord keyEq shared left = sharedBirthWord keyEq shared right
sharedBirthOrderInvariant shared FiniteAdjacentSwapDone = Refl
sharedBirthOrderInvariant {nameEq} {keyEq} shared
  (FiniteAdjacentSwapStep original prior left right suffix _ diamond result target tail) =
    trans (sharedBirthSwap nameEq keyEq shared original prior left right suffix diamond result)
      (sharedBirthOrderInvariant shared tail)

private
0 noElemEmpty : {a : Type} -> {value : a} -> Not (Elem value [])
noElemEmpty Here impossible
noElemEmpty (There _) impossible

private
sharedKeySpec : CoeffectSpec Bool
sharedKeySpec = MkCoeffectSpec [False] (UniqueCons noElemEmpty UniqueNil)

private
parentYield : StepEffect Bool (const Unit) Unit Unit [] emptySpec
parentYield = MkStepEffect (Just 0)
  (\NoDepValues, before => Right (before, id))
  (\NoDepValues, before, after, inverse, outcome, canonical =>
    replace {p = \run => case run of
      Left _ => Unit
      Right (next, undo) => undo (normalizeLocal emptySpec next) = before} outcome canonical)

private
transientParent : Component Bool (const Unit) Unit Unit
transientParent = MkComponent emptySpec emptySpec [parentYield, parentYield]

private
reservoir : Component Bool (const Unit) Unit Unit
reservoir = MkComponent emptySpec sharedKeySpec
  [MkStepEffect Nothing (\NoDepValues, _ => Left ()) (\NoDepValues, _, _, _, outcome, _ =>
    case outcome of Refl impossible)]

private
TransientState : Type
TransientState = SystemState Nat Bool (const Unit) Unit Unit

private
transientStart : TransientState
transientStart = MkSystemState () emptyContext

private
transientNames : DecEq Nat
transientNames = %search

private
transientKeys : DecEq Bool
transientKeys = %search

private
0 getChecked : {t : Type} -> (result : Maybe t) -> isJust result = True -> t
getChecked (Just value) _ = value
getChecked Nothing Refl impossible

private
traceWord : (packed : Bool) -> List (Action Nat Bool (const Unit) Unit Unit)
traceWord False =
  [OInsert 0 Root transientParent, LBegin 0,
   OInsert 1 (ChildOf 0) reservoir, LAdvance 0, ORetire 1, ORemove 1,
   OInsert 2 Root reservoir, ORetire 2, ORemove 2,
   OInsert 3 (ChildOf 0) reservoir, LAdvance 0, ORetire 3, ORemove 3]
traceWord True =
  [OInsert 0 Root transientParent, OInsert 2 Root reservoir, ORetire 2, ORemove 2,
   LBegin 0, OInsert 1 (ChildOf 0) reservoir, LAdvance 0, ORetire 1, ORemove 1,
   OInsert 3 (ChildOf 0) reservoir, LAdvance 0, ORetire 3, ORemove 3]

private
0 transientTape : (packed : Bool) ->
  CertifiedActionTrace Nat Bool Unit Unit (const Unit) transientNames transientKeys transientStart
transientTape False = getChecked (buildCertifiedActionTrace transientNames transientKeys (traceWord False) transientStart) Refl
transientTape True = getChecked (buildCertifiedActionTrace transientNames transientKeys (traceWord True) transientStart) Refl

||| Only 0 runs lifecycle steps. The other three names are inert reservations,
||| not competing active providers, and all three are absent at both endpoints.
export
0 transientEndpoints : (packed : Bool) ->
  ( supportSet @{transientNames} @{transientKeys} (certifiedFinal (transientTape packed))
  , quiet @{transientNames} @{transientKeys} (certifiedFinal (transientTape packed))
  , noFailedFibers (certifiedFinal (transientTape packed)) ) = ([0], True, True)
transientEndpoints False = Refl
transientEndpoints True = Refl

||| An availability-respecting, physically packed execution can lie outside
||| the component of a closing-free trace under *any number* of literal local
||| diamonds. The transient root reservation (2) can be placed in front of
||| lifecycle without a guard failure if the entire lifetime is moved at once.
||| No chain of single-step swaps can achieve this: it would reverse births
||| 1 and 2, which claim the same key even though neither reaches the endpoint.
|||
||| This also identifies the obstruction to the sorter's whole actor block,
||| not just a bad target order: a disciplined replay keeps both child yields
||| between 0's Begin and Finish (both require its Reloading cursor). Any
||| `ActorLifecycleOnly` body for 0 puts the two yields in its core, because
||| the forced-root bundle comes *after* the core and has no generated births.
||| The invariant fixes key birth order [1,2,3], so the root insertion of 2
||| would have to be inside that core. The core grammar excludes root births.
||| This argument uses a singleton support order; choosing another support
||| linearization cannot release the transient reservation.
export
0 noAdjacentReplayToPackedTransientTrace :
  (protocol : RegistrationProtocol Bool (const Unit) Unit Unit) ->
  Not (FiniteAdjacentSwapDerivation Nat Bool Unit Unit (const Unit) protocol transientNames transientKeys
    (certifiedTrace (transientTape False)) (certifiedTrace (transientTape True)))
noAdjacentReplayToPackedTransientTrace protocol route =
  case sharedBirthOrderInvariant {nameEq = transientNames} {keyEq = transientKeys} False route of
    Refl impossible
