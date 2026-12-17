module DGamma.R220ExactGuardMonoids

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5Def19NativeProvision
import DGamma.CP5Def19OwnedIterations
import DGamma.CP5ExactGuardLegal
import DGamma.Effects
import DGamma.R220Def19ExactNonVacuity
import DGamma.Section3Example
import Data.List.Elem

%default total
%unbound_implicits off

public export
PairFrame : Type
PairFrame = Nat -> CoeffectContext ToyKey ToyValue

||| All six owned rows, the ambient, and an arbitrary full frame of all
||| other named tables. Legal reachability is not used in the paper laws.
public export
PairGamma : Type
PairGamma = FullGamma ToyRuntime PairFrame PairShape

public export
PairRow : PairRole -> Type
PairRow role = OwnedTable ToyKey ToyValue (componentProvisions (roleComponent role))

public export
record PairStage (actor : Nat) where
  constructor PairStageAt
  stageRole : PairRole
  0 stageOwner : roleName stageRole = actor
  exactStage : OwnedIteration (PairRow stageRole)
  0 inProgram : Elem exactStage (roleProgram stageRole)

public export
pairStageEffect : (actor : Nat) -> PairStage actor -> EffFn PairGamma
pairStageEffect actor (PairStageAt role _ stage _) = singletonEff providerTick (roleSlot role) stage

public export
roleOf : Nat -> Maybe PairRole
roleOf 0 = Just Registrar0
roleOf 1 = Just Provider1
roleOf 2 = Just Provider2
roleOf 4 = Just Registrar4
roleOf 5 = Just Provider5
roleOf 6 = Just Provider6
roleOf _ = Nothing

0 roleLookup : (role : PairRole) -> roleOf (roleName role) = Just role
roleLookup Registrar0 = Refl
roleLookup Provider1 = Refl
roleLookup Provider2 = Refl
roleLookup Registrar4 = Refl
roleLookup Provider5 = Refl
roleLookup Provider6 = Refl

0 roleInjective : (a, b : PairRole) -> roleName a = roleName b -> a = b
roleInjective a b same = justInj (trans (sym (roleLookup a)) (trans (cong roleOf same) (roleLookup b)))
  where
    0 justInj : {0 a, b : PairRole} -> Just a = Just b -> a = b
    justInj Refl = Refl

public export
PairWord : Nat -> Type
PairWord actor = ExactIteratorWord PairGamma (PairStage actor)

OwnedRoleWord : (role : PairRole) -> Type
OwnedRoleWord role = OwnedWord {world = ToyRuntime} {frame = PairFrame} (roleSlot role) (roleProgram role)

0 sameStageWord : (role, other : PairRole) -> roleName role = roleName other ->
  (step : OwnedIteration (PairRow other)) -> Elem step (roleProgram other) -> OwnedRoleWord role
sameStageWord role other same step at = case roleInjective role other same of
  Refl => OwnedForward at

0 sameInverseWord : (role, other : PairRole) -> roleName role = roleName other ->
  (step : OwnedIteration (PairRow other)) -> Elem step (roleProgram other) -> PairGamma -> OwnedRoleWord role
sameInverseWord role other same step at origin = case roleInjective role other same of
  Refl => OwnedInverse at origin

0 stageForward : (role, other : PairRole) -> (same : roleName role = roleName other) ->
  (step : OwnedIteration (PairRow other)) -> (at : Elem step (roleProgram other)) -> (x : PairGamma) ->
  runOwned providerTick (sameStageWord role other same step at) x = fst (singletonEff providerTick (roleSlot other) step x)
stageForward role other same step at x with (roleInjective role other same)
  stageForward role role same step at x | Refl = runOwnedForward providerTick (roleSlot role) step at x

0 stageInverse : (role, other : PairRole) -> (same : roleName role = roleName other) ->
  (step : OwnedIteration (PairRow other)) -> (at : Elem step (roleProgram other)) -> (origin, x : PairGamma) ->
  runOwned providerTick (sameInverseWord role other same step at origin) x = snd (singletonEff providerTick (roleSlot other) step origin) x
stageInverse role other same step at origin x with (roleInjective role other same)
  stageInverse role role same step at origin x | Refl = runOwnedInverse providerTick (roleSlot role) step at origin x

0 compileAt : (actor : Nat) -> (word : PairWord actor) -> (role : PairRole) -> roleName role = actor ->
  (decoded : OwnedRoleWord role **
    (x : PairGamma) -> runOwned providerTick decoded x = runExactIteratorWord (pairStageEffect actor) word x)
compileAt actor ExactIdentity role owner =
  (OwnedIdentity ** runOwnedIdentity providerTick (roleSlot role) (roleProgram role))
compileAt actor (ExactForward (PairStageAt other which step at)) role owner =
  (sameStageWord role other (trans owner (sym which)) step at ** stageForward role other (trans owner (sym which)) step at)
compileAt actor (ExactInverse (PairStageAt other which step at) origin) role owner =
  (sameInverseWord role other (trans owner (sym which)) step at origin ** stageInverse role other (trans owner (sym which)) step at origin)
compileAt actor (ExactCompose after before) role owner =
  case (compileAt actor after role owner, compileAt actor before role owner) of
    ((a ** readsA), (b ** readsB)) => (OwnedCompose a b ** \x =>
      trans (runOwnedCompose providerTick a b x)
        (trans (cong (runOwned providerTick a) (readsB x))
          (readsA (runExactIteratorWord (pairStageEffect actor) before x))))

0 locateWordRole : (actor : Nat) -> (word : PairWord actor) ->
  Either ((x : PairGamma) -> runExactIteratorWord (pairStageEffect actor) word x = x)
    (role : PairRole ** roleName role = actor)
locateWordRole actor ExactIdentity = Left (\_ => Refl)
locateWordRole actor (ExactForward (PairStageAt role owner _ _)) = Right (role ** owner)
locateWordRole actor (ExactInverse (PairStageAt role owner _ _) _) = Right (role ** owner)
locateWordRole actor (ExactCompose after before) =
  case locateWordRole actor after of
    Right known => Right known
    Left pureAfter => case locateWordRole actor before of
      Right known => Right known
      Left pureBefore => Left (\x => trans (pureAfter (runExactIteratorWord (pairStageEffect actor) before x)) (pureBefore x))

0 pairWordsCommute : (left, right : Nat) -> Not (left = right) ->
  (f : PairWord left) -> (g : PairWord right) -> (s : PairGamma) ->
  runExactIteratorWord (pairStageEffect right) g (runExactIteratorWord (pairStageEffect left) f s) =
  runExactIteratorWord (pairStageEffect left) f (runExactIteratorWord (pairStageEffect right) g s)
pairWordsCommute left right diff f g s =
  case (locateWordRole left f, locateWordRole right g) of
    (Left fId, _) => trans (cong (runExactIteratorWord (pairStageEffect right) g) (fId s))
      (sym (fId (runExactIteratorWord (pairStageEffect right) g s)))
    (_, Left gId) => trans (gId (runExactIteratorWord (pairStageEffect left) f s))
      (cong (runExactIteratorWord (pairStageEffect left) f) (sym (gId s)))
    (Right (a ** ownerA), Right (b ** ownerB)) => case (compileAt left f a ownerA, compileAt right g b ownerB) of
      ((l ** readsL), (r ** readsR)) =>
        trans (sym (readsR (runExactIteratorWord (pairStageEffect left) f s)))
          (trans (cong (runOwned providerTick r) (sym (readsL s)))
            (trans (sym (exactCommute (exactPairRoles {frame = PairFrame} a b
              (\eq => diff (trans (sym ownerA) (trans eq ownerB)))) l r s))
              (trans (cong (runOwned providerTick l) (readsR s))
                (readsL (runExactIteratorWord (pairStageEffect right) g s)))))

0 pairStageStable : (actor, other : Nat) -> Not (actor = other) ->
  (current : PairStage actor) -> (word : PairWord other) -> (s, x : PairGamma) ->
  snd (pairStageEffect actor current (runExactIteratorWord (pairStageEffect other) word s)) x =
  snd (pairStageEffect actor current s) x
pairStageStable actor other diff (PairStageAt role owner step at) word s x =
  case locateWordRole other word of
    Left inert => cong (\state => snd (singletonEff providerTick (roleSlot role) step state) x) (inert s)
    Right (peer ** ownsPeer) => case compileAt other word peer ownsPeer of
      (decoded ** reads) => trans
        (cong (\origin => snd (singletonEff providerTick (roleSlot role) step origin) x) (sym (reads s)))
        (trans (sym (runOwnedInverse providerTick (roleSlot role) step at (runOwned providerTick decoded s) x))
          (trans (exactLeftStable (exactPairRoles {frame = PairFrame} role peer
            (\eq => diff (trans (sym owner) (trans eq ownsPeer)))) at decoded s x)
            (runOwnedInverse providerTick (roleSlot role) step at s x)))

||| Exact (18) and bilateral (19) for the actual six-role program alphabet,
||| including all inverses and forwards of the never-dispatched providers.
public export
0 pairExactIteratorLaws : ExactIteratorPairwise Nat PairGamma PairStage pairStageEffect
pairExactIteratorLaws = MkExactIteratorPairwise pairWordsCommute pairStageStable
