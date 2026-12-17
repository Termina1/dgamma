module DGamma.CP5NativeCandidateRootBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5NativeCandidateSiteMap
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

private
0 rootBirthPair : {name, key, world, error : Type} -> {value : key -> Type} ->
  Nat -> Nat -> Action name key value world error -> List (RegistrationGeneration name, RegistrationGeneration name)
rootBirthPair left right (OInsert actor Root _) = [(MkRegistrationGeneration actor left, MkRegistrationGeneration actor right)]
rootBirthPair _ _ _ = []

||| The physical root-birth pair list is read from the exact root-input
||| correspondence. Its ordinals count all transitions, not only commands.
public export
0 candidateRootBirthPairs :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {0 startL, endL, startR, endR : SystemState name key value world error} ->
  {0 left : Transitions startL endL} -> {0 right : Transitions startR endR} ->
  Nat -> Nat -> SameExternalOrchestration ne left right ->
  List (RegistrationGeneration name, RegistrationGeneration name)
candidateRootBirthPairs lo ro SameExternalOrchestrationEnd = []
candidateRootBirthPairs lo ro (SkipLeftInternal _ _ _ rest) = candidateRootBirthPairs (S lo) ro rest
candidateRootBirthPairs lo ro (SkipRightInternal _ _ _ rest) = candidateRootBirthPairs lo (S ro) rest
candidateRootBirthPairs lo ro (MatchExternalInput action _ _ _ _ _ _ _ _ rest) =
  rootBirthPair lo ro action ++ candidateRootBirthPairs (S lo) (S ro) rest

private
0 internalNotRootBirth : {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {start, end : SystemState name key value world error} -> (edge : Transition start end) ->
  Not (RootOrchestrationStep ne edge) -> isExternalRootBirthAction (transitionAction edge) = False
internalNotRootBirth edge notExternal = atAction (transitionAction edge) Refl
  where
    0 atAction : (action : Action name key value world error) -> transitionAction edge = action ->
      isExternalRootBirthAction action = False
    atAction (OInsert _ Root _) exact = void (notExternal (RootInsertStep exact))
    atAction (OInsert _ (ChildOf _) _) _ = Refl
    atAction (ORetire _) _ = Refl
    atAction (ORemove _) _ = Refl
    atAction (LBegin _) _ = Refl
    atAction (LAdvance _) _ = Refl
    atAction (LDivert _) _ = Refl
    atAction (LLeave _) _ = Refl
    atAction (LUnload _) _ = Refl

||| Equations only on the finite physical root-birth rows suffice for the
||| historical root correspondence; unrelated root lifetimes cannot be used
||| to reassign child subtrees (Thm. 73 proof, lines 2359–2363).
export
0 candidateRootBirthsCoupled :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {startL, endL, startR, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  (lo, ro : Nat) -> (roots : SameExternalOrchestration ne left right) ->
  (mapping : RegistrationGenerationBijection name) ->
  (0 pairs : (a, b : RegistrationGeneration name) -> Elem (a, b) (candidateRootBirthPairs lo ro roots) ->
    generationForward mapping a = b) -> ExternalRootBirthCorrespondence mapping lo left ro right
candidateRootBirthsCoupled lo ro SameExternalOrchestrationEnd mapping pairs = ExternalRootBirthCorrespondenceEnd
candidateRootBirthsCoupled lo ro (SkipLeftInternal edge rest internal matched) mapping pairs =
  SkipLeftNonExternalRootBirth (transitionAction edge) edge rest Refl (internalNotRootBirth edge internal)
    (candidateRootBirthsCoupled (S lo) ro matched mapping pairs)
candidateRootBirthsCoupled {left = NoTransitions} lo ro (SkipRightInternal edge rest internal matched) mapping pairs =
  SkipRightNonExternalRootBirth (transitionAction edge) edge rest Refl (internalNotRootBirth edge internal)
    (candidateRootBirthsCoupled lo (S ro) matched mapping pairs)
candidateRootBirthsCoupled {left = MoreTransitions _ _} lo ro (SkipRightInternal edge rest internal matched) mapping pairs =
  SkipRightNonExternalRootBirth (transitionAction edge) edge rest Refl (internalNotRootBirth edge internal)
    (candidateRootBirthsCoupled lo (S ro) matched mapping pairs)
candidateRootBirthsCoupled lo ro (MatchExternalInput (OInsert actor Root comp) le ls _ re rs _ el er rest) mapping pairs =
  MatchExternalRootBirth le ls re rs el er (pairs _ _ Here)
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping (\a, b, found => pairs a b (There found)))
candidateRootBirthsCoupled lo ro (MatchExternalInput (OInsert actor (ChildOf parent) comp) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (ORetire actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (ORemove actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LBegin actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LAdvance actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LDivert actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LLeave actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))
candidateRootBirthsCoupled lo ro (MatchExternalInput (LUnload actor) le ls _ re rs _ el er rest) mapping pairs =
  SkipLeftNonExternalRootBirth _ le ls el Refl (SkipRightNonExternalRootBirth _ re rs er Refl
    (candidateRootBirthsCoupled (S lo) (S ro) rest mapping pairs))

private
record LocatedRootPair {name, key, world, error : Type} {value : key -> Type}
  {startL, endL, startR, endR : SystemState name key value world error}
  (left : Transitions startL endL) (right : Transitions startR endR)
  (lo, ro : Nat) (leftStamp, rightStamp : RegistrationGeneration name) where
  constructor MkLocatedRootPair
  actor : name
  component : Component key value world error
  rootAtL : LocatedActionOccurrence (OInsert actor Root component) left
  rootAtR : LocatedActionOccurrence (OInsert actor Root component) right
  0 stampAtL : leftStamp = MkRegistrationGeneration actor (lo + locatedActionOrdinal rootAtL)
  0 stampAtR : rightStamp = MkRegistrationGeneration actor (ro + locatedActionOrdinal rootAtR)

private
0 rootPairPastLeft :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, cut, endL, startR, endR : SystemState name key value world error} -> {right : Transitions startR endR} ->
  (edge : Transition before cut) -> (tail : Transitions cut endL) ->
  {lo, ro : Nat} -> {leftStamp, rightStamp : RegistrationGeneration name} ->
  LocatedRootPair tail right (S lo) ro leftStamp rightStamp ->
  LocatedRootPair (MoreTransitions edge tail) right lo ro leftStamp rightStamp
rootPairPastLeft {name} {key} {world} {error} {value} edge tail {lo} (MkLocatedRootPair actor component atL atR exactL exactR) =
  MkLocatedRootPair actor component
    (currentBirthPrependLocation name key world error value edge tail (OInsert actor Root component) atL) atR
    (trans exactL (cong (MkRegistrationGeneration actor) (trans (plusSuccRightSucc lo (locatedActionOrdinal atL))
      (cong (lo +) (sym (currentBirthPrependOrdinal name key world error value edge tail (OInsert actor Root component) atL)))))) exactR

private
0 rootPairPastRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, cut, endR, startL, endL : SystemState name key value world error} -> {left : Transitions startL endL} ->
  (edge : Transition before cut) -> (tail : Transitions cut endR) ->
  {lo, ro : Nat} -> {leftStamp, rightStamp : RegistrationGeneration name} ->
  LocatedRootPair left tail lo (S ro) leftStamp rightStamp ->
  LocatedRootPair left (MoreTransitions edge tail) lo ro leftStamp rightStamp
rootPairPastRight {name} {key} {world} {error} {value} edge tail {ro} (MkLocatedRootPair actor component atL atR exactL exactR) =
  MkLocatedRootPair actor component atL
    (currentBirthPrependLocation name key world error value edge tail (OInsert actor Root component) atR) exactL
    (trans exactR (cong (MkRegistrationGeneration actor) (trans (plusSuccRightSucc ro (locatedActionOrdinal atR))
      (cong (ro +) (sym (currentBirthPrependOrdinal name key world error value edge tail (OInsert actor Root component) atR))))))

private
0 splitRows : {a : Type} -> {x : a} -> (ls : List a) -> {rs : List a} -> Elem x (ls ++ rs) -> Either (Elem x ls) (Elem x rs)
splitRows [] found = Right found
splitRows (_ :: _) Here = Left Here
splitRows (_ :: ls) (There later) = case splitRows ls later of
  Left found => Left (There found)
  Right found => Right found

private
0 rootPairAtHeads :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {startL, cutL, endL, startR, cutR, endR : SystemState name key value world error} ->
  (stepL : Transition startL cutL) -> (tailL : Transitions cutL endL) ->
  (stepR : Transition startR cutR) -> (tailR : Transitions cutR endR) ->
  (lo, ro : Nat) -> (action : Action name key value world error) ->
  transitionAction stepL = action -> transitionAction stepR = action ->
  {a, b : RegistrationGeneration name} -> Elem (a, b) (rootBirthPair lo ro action) ->
  LocatedRootPair (MoreTransitions stepL tailL) (MoreTransitions stepR tailR) lo ro a b
rootPairAtHeads stepL tailL stepR tailR lo ro (OInsert actor Root component) l r Here =
  MkLocatedRootPair actor component (MkLocatedActionOccurrence _ _ NoTransitions stepL tailL l Refl)
    (MkLocatedActionOccurrence _ _ NoTransitions stepR tailR r Refl)
    (cong (MkRegistrationGeneration actor) (sym (plusZeroRightNeutral lo)))
    (cong (MkRegistrationGeneration actor) (sym (plusZeroRightNeutral ro)))
rootPairAtHeads _ _ _ _ _ _ (OInsert _ Root _) _ _ (There none) = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (OInsert _ (ChildOf _) _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (ORetire _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (ORemove _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (LBegin _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (LAdvance _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (LDivert _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (LLeave _) _ _ none = void (uninhabited none)
rootPairAtHeads _ _ _ _ _ _ (LUnload _) _ _ none = void (uninhabited none)

private
0 locateRootPair :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} ->
  {startL, endL, startR, endR : SystemState name key value world error} ->
  {left : Transitions startL endL} -> {right : Transitions startR endR} ->
  (lo, ro : Nat) -> (roots : SameExternalOrchestration ne left right) -> {a, b : RegistrationGeneration name} ->
  Elem (a, b) (candidateRootBirthPairs lo ro roots) -> LocatedRootPair left right lo ro a b
locateRootPair lo ro SameExternalOrchestrationEnd none = void (uninhabited none)
locateRootPair lo ro (SkipLeftInternal edge rest _ later) member = rootPairPastLeft edge rest (locateRootPair (S lo) ro later member)
locateRootPair {left = NoTransitions} lo ro (SkipRightInternal edge rest _ later) member =
  rootPairPastRight edge rest (locateRootPair lo (S ro) later member)
locateRootPair {left = MoreTransitions _ _} lo ro (SkipRightInternal edge rest _ later) member =
  rootPairPastRight edge rest (locateRootPair lo (S ro) later member)
locateRootPair lo ro (MatchExternalInput action le ls _ re rs _ el er rest) member = case splitRows (rootBirthPair lo ro action) member of
  Left current => rootPairAtHeads le ls re rs lo ro action el er current
  Right later => rootPairPastLeft le ls (rootPairPastRight re rs (locateRootPair (S lo) (S ro) rest later))

||| The common-site permutation and the literal chronological root word
||| pick the same root peer: raw uniqueness excludes another target birth
||| at that external name. This supplies CP3's ordered root-generation link.
export
0 candidateRootBirthsFromSites :
  {name, key, world, error : Type} -> {value : key -> Type} -> {ne : DecEq name} -> {ke : DecEq key} ->
  {initial, endL, endR : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} ->
  (sites : LiteralSiteReplay left right) -> UniqueRawNameInsertions name key world error value ne ke right ->
  SameExternalOrchestration ne left right -> ExternalRootBirthCorrespondence (generationThroughSites (literalSiteMap sites)) 0 left 0 right
candidateRootBirthsFromSites sites uniqueR external =
  candidateRootBirthsCoupled 0 0 external (generationThroughSites (literalSiteMap sites)) matchRow
  where
    0 matchRow : (a, b : RegistrationGeneration name) -> Elem (a, b) (candidateRootBirthPairs 0 0 external) ->
      generationForward (generationThroughSites (literalSiteMap sites)) a = b
    matchRow a b member = case locateRootPair 0 0 external member of
      MkLocatedRootPair actor component atL atR stampL stampR => case locatedPeer sites atL of
        (target ** mappedSite) => trans (cong (moveBirthOrdinal (renameForward (literalSiteMap sites))) stampL)
          (trans (cong (MkRegistrationGeneration actor) (trans mappedSite
            (uniqueInsertionPosition uniqueR actor Root Root component component target atR))) (sym stampR))
