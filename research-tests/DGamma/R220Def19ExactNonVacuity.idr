module DGamma.R220Def19ExactNonVacuity

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalCheckedWord

import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.Metatheory
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.R220NormalFormTape
import DGamma.Section3Example
import Data.List.Elem
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| All six distinct birth owners on each real tape, not just the two
||| L-Finish owners. In particular the four inactive reserving fibers are
||| full two-stage providers, not identity substitutes for unexecuted stages.
public export
data PairRole = Registrar0 | Provider1 | Provider2 | Registrar4 | Provider5 | Provider6

public export
roleName : PairRole -> Nat
roleName Registrar0 = 0
roleName Provider1 = 1
roleName Provider2 = 2
roleName Registrar4 = 4
roleName Provider5 = 5
roleName Provider6 = 6

public export
roleComponent : PairRole -> Component ToyKey ToyValue ToyRuntime String
roleComponent Registrar0 = r174ProvisionParent
roleComponent Provider1 = DGamma.CalculusChecks.providerComponent
roleComponent Provider2 = DGamma.CalculusChecks.providerComponent
roleComponent Registrar4 = r174ProvisionParent
roleComponent Provider5 = DGamma.CalculusChecks.providerComponent
roleComponent Provider6 = DGamma.CalculusChecks.providerComponent

public export
EmptyRow, ProvisionRow : Type
EmptyRow = OwnedTable ToyKey ToyValue toyEmptySpec
ProvisionRow = OwnedTable ToyKey ToyValue toySpecA

public export
PairShape : List Type
PairShape = [EmptyRow, ProvisionRow, ProvisionRow, EmptyRow, ProvisionRow, ProvisionRow]

public export
roleSlot : (role : PairRole) -> Slot (OwnedTable ToyKey ToyValue (componentProvisions (roleComponent role))) PairShape
roleSlot Registrar0 = AtHead
roleSlot Provider1 = AtTail AtHead
roleSlot Provider2 = AtTail (AtTail AtHead)
roleSlot Registrar4 = AtTail (AtTail (AtTail AtHead))
roleSlot Provider5 = AtTail (AtTail (AtTail (AtTail AtHead)))
roleSlot Provider6 = AtTail (AtTail (AtTail (AtTail (AtTail AtHead))))

public export
roleProgram : (role : PairRole) -> List (OwnedIteration (OwnedTable ToyKey ToyValue (componentProvisions (roleComponent role))))
roleProgram Registrar0 = [idleStage (Just 0)]
roleProgram Provider1 = providerStages
roleProgram Provider2 = providerStages
roleProgram Registrar4 = [idleStage (Just 0)]
roleProgram Provider5 = providerStages
roleProgram Provider6 = providerStages

0 registrarModel : NativeProgramModel providerTick (componentProgram r174ProvisionParent) [idleStage (Just 0)]
registrarModel = ModelStep (MkNativeStageModel Refl
  (\NoDepValues, (MkLocalState w table) => ExactRight Refl (\(MkLocalState w' table') => Refl))) ModelEmpty

||| The parents really yield catalogue tag 0 at their singleton steps. The
||| reservation components retain both real callbacks and their continuation.
public export
0 roleModel : (role : PairRole) ->
  NativeProgramModel providerTick (componentProgram (roleComponent role)) (roleProgram role)
roleModel Registrar0 = registrarModel
roleModel Provider1 = providerIsModelled
roleModel Provider2 = providerIsModelled
roleModel Registrar4 = registrarModel
roleModel Provider5 = providerIsModelled
roleModel Provider6 = providerIsModelled

slotIndex : {0 a : Type} -> {0 rows : List Type} -> Slot a rows -> Nat
slotIndex AtHead = 0
slotIndex (AtTail more) = S (slotIndex more)

0 unequalSlotsSeparate : {0 a, b : Type} -> {0 rows : List Type} ->
  (left : Slot a rows) -> (right : Slot b rows) -> Not (slotIndex left = slotIndex right) -> Separate left right
unequalSlotsSeparate AtHead AtHead different = void (different Refl)
unequalSlotsSeparate AtHead (AtTail _) different = HeadTail
unequalSlotsSeparate (AtTail _) AtHead different = TailHead
unequalSlotsSeparate (AtTail left) (AtTail right) different =
  TailTail (unequalSlotsSeparate left right (\eq => different (cong S eq)))

actorAtSlot : Nat -> Nat
actorAtSlot 0 = 0
actorAtSlot 1 = 1
actorAtSlot 2 = 2
actorAtSlot 3 = 4
actorAtSlot 4 = 5
actorAtSlot (S (S (S (S (S _))))) = 6

0 actorFromSlot : (role : PairRole) -> actorAtSlot (slotIndex (roleSlot role)) = roleName role
actorFromSlot Registrar0 = Refl
actorFromSlot Provider1 = Refl
actorFromSlot Provider2 = Refl
actorFromSlot Registrar4 = Refl
actorFromSlot Provider5 = Refl
actorFromSlot Provider6 = Refl

||| Eq. (18) compares full ambient, all six complete ordered rows, and any
||| frame. Eq. (19) covers every reachable continuation and every origin of
||| an inverse, including those of the four dormant provider programs.
public export
0 exactPairRoles : {frame : Type} -> (left, right : PairRole) -> Not (roleName left = roleName right) ->
  ExactOwnedIndependent {frame} providerTick (roleSlot left) (roleSlot right) (roleProgram left) (roleProgram right)
exactPairRoles left right distinct = separateOwnedIndependent providerTick (roleSlot left) (roleSlot right)
  (unequalSlotsSeparate (roleSlot left) (roleSlot right) (\eq => distinct
    (trans (sym (actorFromSlot left)) (trans (cong actorAtSlot eq) (actorFromSlot right)))))
  (roleProgram left) (roleProgram right)

public export
PairBirth : Type
PairBirth = (Nat, Component ToyKey ToyValue ToyRuntime String)

public export
births : {0 first, end : PairState} -> Transitions first end -> List PairBirth
births NoTransitions = []
births (MoreTransitions (Fired _ _ (OInsert n _ component) _ _) rest) = (n, component) :: births rest
births (MoreTransitions (Fired _ _ (ORetire _) _ _) rest) = births rest
births (MoreTransitions (Fired _ _ (ORemove _) _ _) rest) = births rest
births (MoreTransitions (Fired _ _ (LBegin _) _ _) rest) = births rest
births (MoreTransitions (Fired _ _ (LAdvance _) _ _) rest) = births rest
births (MoreTransitions (Fired _ _ (LDivert _) _ _) rest) = births rest
births (MoreTransitions (Fired _ _ (LLeave _) _ _) rest) = births rest
births (MoreTransitions (Fired _ _ (LUnload _) _ _) rest) = births rest

public export
data HasRole : PairBirth -> Type where
  BornRole : (role : PairRole) ->
    (0 nativeModel : NativeProgramModel providerTick (componentProgram (roleComponent role)) (roleProgram role)) ->
    HasRole (roleName role, roleComponent role)

0 knownRole : (role : PairRole) -> HasRole (roleName role, roleComponent role)
knownRole role = BornRole role (roleModel role)

0 atBirth : {0 birth : PairBirth} -> {0 word : List PairBirth} ->
  Elem birth word -> All HasRole word -> HasRole birth
atBirth Here (role :: _) = role
atBirth (There later) (_ :: rest) = atBirth later rest

public export
record ExactBornPair (left, right : PairBirth) where
  constructor MkExactBornPair
  leftRole : HasRole left
  rightRole : HasRole right
  0 exact : {frame : Type} -> case (leftRole, rightRole) of
    (BornRole a _, BornRole b _) => ExactOwnedIndependent {frame} providerTick
      (roleSlot a) (roleSlot b) (roleProgram a) (roleProgram b)

0 rolesGiveExact : {0 left, right : PairBirth} -> (l : HasRole left) -> (r : HasRole right) ->
  Not (fst left = fst right) -> ExactBornPair left right
rolesGiveExact left@(BornRole a _) right@(BornRole b _) neq = MkExactBornPair left right
  (exactPairRoles a b neq)

||| The actual birth scan is exhaustive. Any two distinct birth owners on
||| the real tape recover exact total Def. 19, even if neither was advanced.
public export
record ExactPairTape {0 first, end : PairState} (tape : Transitions first end) where
  constructor MkExactPairTape
  0 actualBirths : All HasRole (births tape)
  0 actualDistinct : {0 left, right : PairBirth} -> Elem left (births tape) -> Elem right (births tape) ->
    Not (fst left = fst right) -> ExactBornPair left right

0 exactFromBirths : {0 first, end : PairState} -> {0 tape : Transitions first end} ->
  All HasRole (births tape) -> ExactPairTape tape
exactFromBirths all = MkExactPairTape all (\l, r, neq => rolesGiveExact (atBirth l all) (atBirth r all) neq)

||| Def. 19 premises as proof terms over the two licensed eighteen-edge
||| originals, not assumptions of either existing endpoint theorem.
public export
0 pairExactAB : ExactPairTape pairAB
pairExactAB = exactFromBirths [knownRole Registrar4, knownRole Registrar0,
  knownRole Provider5, knownRole Provider6, knownRole Provider1, knownRole Provider2]

public export
0 pairExactBA : ExactPairTape pairBA
pairExactBA = exactFromBirths [knownRole Registrar4, knownRole Registrar0,
  knownRole Provider1, knownRole Provider6, knownRole Provider5, knownRole Provider2]

public export
0 licensedPairExactDef19 : (ExactPairTape pairAB, ExactPairTape pairBA)
licensedPairExactDef19 = (pairExactAB, pairExactBA)

public export
0 exactPairNativeLengths : (transitionCount pairAB = 18, transitionCount pairBA = 18)
exactPairNativeLengths = (Refl, Refl)

0 actionBirths : List PairAction -> List PairBirth
actionBirths [] = []
actionBirths (OInsert n _ comp :: rest) = (n, comp) :: actionBirths rest
actionBirths (_ :: rest) = actionBirths rest

0 wordBirths : {0 first, end : PairState} -> {0 tape : Transitions first end} -> {actions : List PairAction} ->
  CanonicalWord pairNames pairKeys actions tape -> births tape = actionBirths actions
wordBirths WordEnd = Refl
wordBirths (WordStep (OInsert n _ comp) _ _ _ tail) = cong ((n, comp) ::) (wordBirths tail)
wordBirths (WordStep (ORetire _) _ _ _ tail) = wordBirths tail
wordBirths (WordStep (ORemove _) _ _ _ tail) = wordBirths tail
wordBirths (WordStep (LBegin _) _ _ _ tail) = wordBirths tail
wordBirths (WordStep (LAdvance _) _ _ _ tail) = wordBirths tail
wordBirths (WordStep (LDivert _) _ _ _ tail) = wordBirths tail
wordBirths (WordStep (LLeave _) _ _ _ tail) = wordBirths tail
wordBirths (WordStep (LUnload _) _ _ _ tail) = wordBirths tail

export
0 pairExactNormal : ExactPairTape (licensedTrace licensedPairNormalPlan)
pairExactNormal = exactFromBirths (replace {p = All HasRole} (sym (wordBirths licensedPairPlanWord))
  [knownRole Registrar4, knownRole Registrar0, knownRole Provider6, knownRole Provider2, knownRole Provider5, knownRole Provider1])
