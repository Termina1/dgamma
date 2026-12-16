module DGamma.CP5CanonicalReleaseOrder

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionBoundaryRetained
import DGamma.CP5ConfluenceSortPlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total

||| Declared ownership is independent of the fiber's table, retirement bit,
||| and lifecycle; O-Insert examines the declaration until physical deletion.
public export
record LiveDeclaration (nameEq : DecEq name) (actor : name) (shared : key)
  (state : SystemState name key value world error) where
  constructor MkLiveDeclaration
  declaringFiber : Fiber name key value world error
  0 declarationFound : lookupFiber @{nameEq} actor (registry state) = Just declaringFiber
  0 declarationKey : Elem shared (dependencies (componentProvisions (fiberComponent declaringFiber)))

||| A physical deletion at an actual native edge, not O-Retire's flag write
||| and not a conjectured action occurrence in a permutation.
public export
record DeclarationRelease (nameEq : DecEq name) (actor : name) (shared : key)
  {before, after : SystemState name key value world error} (step : Transition before after) where
  constructor MkDeclarationRelease
  declarationBeforeRelease : LiveDeclaration nameEq actor shared before
  0 releaseOwner : actionOwner (transitionAction step) = actor
  0 releaseDeleted : registry after = deleteBinding @{nameEq} actor (registry before)

private
0 lookupReplacement : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) -> (source : Registry name key value world error) ->
  (old, next : Fiber name key value world error) -> lookupFiber @{nameEq} actor source = Just old ->
  lookupFiber @{nameEq} actor (replaceBinding @{nameEq} actor next source) = Just next
lookupReplacement nameEq actor (MkCoeffectContext entries _) old next found =
  lookupReplaceEntries @{nameEq} actor old next entries found

private
0 ownDeclarationUpdate : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) -> (shared : key) ->
  (before, after : SystemState name key value world error) ->
  (source : LiveDeclaration nameEq actor shared before) ->
  SystemLocalUpdate name key world error value nameEq actor before after ->
  Either (registry after = deleteBinding @{nameEq} actor (registry before))
    (LiveDeclaration nameEq actor shared after)
ownDeclarationUpdate nameEq actor shared (MkSystemState _ _) (MkSystemState _ _)
  (MkLiveDeclaration old found declares) (MkSystemLocalUpdate (LocalInsert next absent)) =
    void (nothingIsNotJust (trans (sym absent) found))
ownDeclarationUpdate nameEq actor shared (MkSystemState _ source) (MkSystemState _ _)
  (MkLiveDeclaration old found declares) (MkSystemLocalUpdate (LocalReplace {oldFiber} @{oldFound} @{same} next)) =
    case justInjective (trans (sym found) oldFound) of
      Refl => Right (MkLiveDeclaration next (lookupReplacement nameEq actor source oldFiber next oldFound)
        (replace {p = \component => Elem shared (dependencies (componentProvisions component))} (sym same) declares))
ownDeclarationUpdate nameEq actor shared (MkSystemState _ source) (MkSystemState _ _)
  claim (MkSystemLocalUpdate LocalDelete) = Left Refl

private
0 preserveOrRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (shared : key) ->
  (before, after : SystemState name key value world error) ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, after)) ->
  LiveDeclaration nameEq actor shared before ->
  Either (DeclarationRelease nameEq actor shared (Fired {before} {afterState = after} nameEq keyEq action tag checked))
    (LiveDeclaration nameEq actor shared after)
preserveOrRelease {name} {key} {world} {error} {value} nameEq keyEq actor shared before after action tag checked claim
  with (decEq @{nameEq} (actionOwner action) actor)
  preserveOrRelease {name} {key} {world} {error} {value} nameEq keyEq actor shared before after action tag checked claim | No distinct =
    Right (MkLiveDeclaration (declaringFiber claim)
      (trans (systemLocalUpdateForeign nameEq actor (actionOwner action) (\same => distinct (sym same)) before after update)
        (declarationFound claim)) (declarationKey claim))
    where
      0 update : SystemLocalUpdate name key world error value nameEq (actionOwner action) before after
      update = applyActionLocalUpdate nameEq keyEq action before after tag (checkedActionProjects nameEq keyEq action before after tag checked)
  preserveOrRelease {name} {key} {world} {error} {value} nameEq keyEq actor shared before after action tag checked claim | Yes same =
    case ownDeclarationUpdate nameEq actor shared before after claim
      (replace {p = \n => SystemLocalUpdate name key world error value nameEq n before after} same
        (applyActionLocalUpdate nameEq keyEq action before after tag (checkedActionProjects nameEq keyEq action before after tag checked))) of
      Left deleted => Left (MkDeclarationRelease claim same deleted)
      Right persists => Right persists

private
0 elemDeclares : (keyEq : DecEq key) -> (k : key) -> (keys : List key) ->
  Elem k keys -> elemDec @{keyEq} k keys = True
elemDeclares keyEq k keys member with (elemDec @{keyEq} k keys) proof observed
  elemDeclares keyEq k keys member | True = Refl
  elemDeclares keyEq k keys member | False = void (elemDecFalseNotElem @{keyEq} k keys observed member)

private
0 oneMatch : (test : a -> Bool) -> (xs : List a) -> (k : a) -> Elem k xs -> test k = True -> any test xs = True
oneMatch test xs k present matched = prove xs present
  where
    0 trueFold : (tail : List a) -> foldl (\accepted, x => accepted || test x) True tail = True
    trueFold [] = Refl
    trueFold (_ :: tail) = trueFold tail

    0 prove : (ys : List a) -> Elem k ys -> any test ys = True
    prove (_ :: tail) Here = rewrite matched in trueFold tail
    prove (x :: xsTail) (There later) = inspect (test x) Refl
      where
        0 inspect : (seen : Bool) -> test x = seen -> any test (x :: xsTail) = True
        inspect True observed = rewrite observed in trueFold xsTail
        inspect False observed = rewrite observed in prove xsTail later

private
0 overlapOfClaim : (keyEq : DecEq key) -> (shared : key) -> (wanted, held : CoeffectSpec key) ->
  Elem shared (dependencies wanted) -> Elem shared (dependencies held) ->
  provisionOverlap @{keyEq} wanted held = True
overlapOfClaim keyEq shared wanted held wants holds = oneMatch
  (\k => elemDec @{keyEq} k (dependencies held)) (dependencies wanted) shared wants
  (elemDeclares keyEq shared (dependencies held) holds)

private
0 presentOverlapBlocks : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (shared : key) ->
  (wanted : CoeffectSpec key) -> (fiber : Fiber name key value world error) ->
  (entries : List (Binding name (FiberAt name key value world error))) ->
  lookupEntries @{nameEq} actor entries = Just fiber ->
  Elem shared (dependencies wanted) ->
  Elem shared (dependencies (componentProvisions (fiberComponent fiber))) ->
  Not (provisionsDisjointFrom {value} {world} {error} @{keyEq} wanted entries = True)
presentOverlapBlocks {value} {world} {error} nameEq keyEq actor shared wanted fiber [] found _ _ _ = nothingIsNotJust found
presentOverlapBlocks {value} {world} {error} nameEq keyEq actor shared wanted fiber (Bind n other :: entries) found wants held yes
  with (decEq @{nameEq} actor n)
  presentOverlapBlocks {value} {world} {error} nameEq keyEq actor shared wanted fiber (Bind actor other :: entries) found wants held yes | Yes Refl =
    clash other (justInjective found) yes
    where
      0 clash : (resident : Fiber name key value world error) -> resident = fiber ->
        not (provisionOverlap @{keyEq} wanted (componentProvisions (fiberComponent resident))) &&
          provisionsDisjointFrom {value} {world} {error} @{keyEq} wanted entries = True -> Void
      clash _ Refl disjoint = absurd (trans (sym (cong not
        (overlapOfClaim keyEq shared wanted (componentProvisions (fiberComponent fiber)) wants held)))
        (boolAndLeft (not (provisionOverlap @{keyEq} wanted (componentProvisions (fiberComponent fiber))))
          (provisionsDisjointFrom {value} {world} {error} @{keyEq} wanted entries) disjoint))
  presentOverlapBlocks {value} {world} {error} nameEq keyEq actor shared wanted fiber (Bind n other :: entries) found wants held yes | No _ =
    presentOverlapBlocks {value} {world} {error} nameEq keyEq actor shared wanted fiber entries found wants held
      (boolAndRight (not (provisionOverlap @{keyEq} wanted (componentProvisions (fiberComponent other))))
        (provisionsDisjointFrom {value} {world} {error} @{keyEq} wanted entries) yes)

private
0 birthBlockedByClaim : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (shared : key) ->
  (before, after : SystemState name key value world error) ->
  (other : name) -> (parent : Parent name) -> (component : Component key value world error) -> (tag : RuleTag) ->
  Elem shared (dependencies (componentProvisions component)) ->
  applyAction @{nameEq} @{keyEq} (OInsert other parent component) before = Just (tag, after) ->
  LiveDeclaration nameEq actor shared before -> Void
birthBlockedByClaim nameEq keyEq actor shared before@(MkSystemState _ (MkCoeffectContext entries _)) after other parent component tag declares birth claim =
  presentOverlapBlocks nameEq keyEq actor shared (componentProvisions component) (declaringFiber claim)
    entries (declarationFound claim) declares (declarationKey claim)
    (snd (sortInsertSource nameEq keyEq other parent component before after tag birth))

public export
data FirstDeclarationRelease : (nameEq : DecEq name) -> (actor : name) -> (shared : key) ->
  {first, lastState : SystemState name key value world error} -> Transitions first lastState -> Type where
  DeclarationReleaseHere : (step : Transition first cut) -> (rest : Transitions cut lastState) ->
    DeclarationRelease nameEq actor shared step -> FirstDeclarationRelease nameEq actor shared (MoreTransitions step rest)
  DeclarationReleaseLater : (step : Transition first cut) -> (rest : Transitions cut lastState) ->
    LiveDeclaration nameEq actor shared first -> LiveDeclaration nameEq actor shared cut ->
    FirstDeclarationRelease nameEq actor shared rest -> FirstDeclarationRelease nameEq actor shared (MoreTransitions step rest)

||| A later insertion of a conflicting claimant forces a *physical deletion*
||| within the intervening checked segment. The witness stops at the first
||| loss of the original claimant and carries its declaration at every cut up
||| to that loss (O-Insert and O-Remove, paper lines 1280–1288).
export
0 declarationReleaseBeforeBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (shared : key) ->
  {first, beforeBirth, afterBirth : SystemState name key value world error} ->
  (between : Transitions first beforeBirth) ->
  AlignedTransitions name key world error value nameEq keyEq between ->
  LiveDeclaration nameEq actor shared first ->
  (other : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  (tag : RuleTag) -> Elem shared (dependencies (componentProvisions component)) ->
  checkedApplyAction @{nameEq} @{keyEq} (OInsert other parent component) beforeBirth = Just (tag, afterBirth) ->
  FirstDeclarationRelease nameEq actor shared between
declarationReleaseBeforeBirth {beforeBirth} {afterBirth} nameEq keyEq actor shared NoTransitions AlignedEnd claim
  other parent component tag declares born = void (birthBlockedByClaim nameEq keyEq actor shared beforeBirth afterBirth
    other parent component tag declares (checkedActionProjects nameEq keyEq (OInsert other parent component) beforeBirth afterBirth tag born) claim)
declarationReleaseBeforeBirth {first} nameEq keyEq actor shared
  (MoreTransitions {middle} (Fired nameEq keyEq action tag checked) rest) (AlignedStep action tag checked rest aligned) claim
  other parent component birthTag declares born =
    case preserveOrRelease nameEq keyEq actor shared first middle action tag checked claim of
      Left released => DeclarationReleaseHere (Fired nameEq keyEq action tag checked) rest released
      Right held => DeclarationReleaseLater (Fired nameEq keyEq action tag checked) rest claim held
        (declarationReleaseBeforeBirth nameEq keyEq actor shared rest aligned held other parent component birthTag declares born)

private
0 lookupViaEntries : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (actor : name) -> (source : Registry name key value world error) ->
  lookupFiber {key} {value} {world} {error} @{nameEq} actor source = lookupEntries @{nameEq} actor (bindings source)
lookupViaEntries nameEq actor (MkCoeffectContext entries _) = Refl

export
0 declarationAfterBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (shared : key) ->
  (before, after : SystemState name key value world error) -> (parent : Parent name) ->
  (component : Component key value world error) -> (tag : RuleTag) ->
  Elem shared (dependencies (componentProvisions component)) ->
  checkedApplyAction @{nameEq} @{keyEq} (OInsert actor parent component) before = Just (tag, after) ->
  LiveDeclaration nameEq actor shared after
declarationAfterBirth nameEq keyEq actor shared before@(MkSystemState ambient source) after parent component tag declares checked =
  MkLiveDeclaration (freshFiber component parent)
    (trans (lookupViaEntries nameEq actor (registry after))
      (trans (cong (lookupEntries @{nameEq} actor) (insertObservedBindings
        (insertRuntimeObservation nameEq keyEq actor parent component ambient source tag after
          (checkedActionProjects nameEq keyEq (OInsert actor parent component) before after tag checked))))
        bornAtHead)) declares
  where
    0 bornAtHead : lookupEntries @{nameEq} actor (Bind actor (freshFiber component parent) :: bindings source) =
      Just (freshFiber component parent)
    bornAtHead with (decEq @{nameEq} actor actor)
      bornAtHead | Yes Refl = Refl
      bornAtHead | No reject = void (reject Refl)

||| The release edge is not just a priority hint. At its actual source a
||| reversed pair would have to insert the next claimant with the old one
||| still resident, irrespective of how meaningful the rest of the replay is.
export
0 noBirthAcrossLiveClaim : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) -> (shared : key) ->
  {first, cut, lastState : SystemState name key value world error} ->
  (left : Transition first cut) -> (right : Transition cut lastState) ->
  LiveDeclaration nameEq actor shared first ->
  (other : name) -> (parent : Parent name) -> (component : Component key value world error) ->
  Elem shared (dependencies (componentProvisions component)) ->
  transitionAction right = OInsert other parent component ->
  Not (LocalRelationalDiamond name key world error value nameEq keyEq left right)
noBirthAcrossLiveClaim {first} nameEq keyEq actor shared left right claim other parent component declares label diamond =
  inspect (movedRight diamond) (trans (movedRightAction diamond) label)
  where
    0 inspect : {after : SystemState name key value world error} ->
      (step : Transition first after) -> transitionAction step = OInsert other parent component -> Void
    inspect (Fired ne ke action tag ran) same = clash ne ke action tag ran same
      where
        0 clash : (ne : DecEq name) -> (ke : DecEq key) -> (a : Action name key value world error) -> (t : RuleTag) ->
          checkedApplyAction @{ne} @{ke} a first = Just (t, after) ->
          a = OInsert other parent component -> Void
        clash ne ke _ t run Refl =
          let 0 transferred : LiveDeclaration ne actor shared first
              transferred = MkLiveDeclaration (declaringFiber claim)
                (trans (lookupFiberDecEqCoherent ne nameEq actor (registry first)) (declarationFound claim))
                (declarationKey claim)
          in birthBlockedByClaim ne ke actor shared first after other parent component t declares
            (checkedActionProjects ne ke (OInsert other parent component) first after t run) transferred
