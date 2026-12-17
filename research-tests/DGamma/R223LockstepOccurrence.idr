module DGamma.R223LockstepOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R223Lockstep
import DGamma.R221PhysicalOccurrence
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import Data.Fin
import Decidable.Equality

%default total
%unbound_implicits off

||| Both occurrences are read from the paired native spines, with their own
||| prefixes, transitions, suffixes and decomposition equations. The index is
||| a physical ordinal, not merely an actor or a label that may occur twice.
public export
record LockstepSite
  (name, key, world, error : Type) (value : key -> Type)
  {first, leftEnd, rightEnd : SystemState name key value world error}
  (left : Transitions first leftEnd) (right : Transitions first rightEnd)
  (point : Nat) where
  constructor MkLockstepSite
  leftSiteLabel : Action name key value world error
  rightSiteLabel : Action name key value world error
  leftSite : LocatedActionOccurrence leftSiteLabel left
  rightSite : LocatedActionOccurrence rightSiteLabel right
  0 leftAtPoint : locatedActionOrdinal leftSite = point
  0 rightAtPoint : locatedActionOrdinal rightSite = point
  0 sameSiteLabel : leftSiteLabel = rightSiteLabel
  0 sameSiteTag : transitionTag (locatedTransition leftSite) = transitionTag (locatedTransition rightSite)
  0 sameSiteBefore : actionBeforeState leftSite = actionBeforeState rightSite
  0 sameSiteAfter : actionAfterState leftSite = actionAfterState rightSite

||| Follow a bounded physical position through both actual spines. Each
||| recursion prepends that side's own transition to its dependent prefix.
export
0 lockstepReadSite :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  NativeLockstep left right -> (point : Fin (transitionCount left)) ->
  LockstepSite name key world error value left right (finToNat point)
lockstepReadSite NativeTogetherEnd FZ impossible
lockstepReadSite NativeTogetherEnd (FS _) impossible
lockstepReadSite (NativeTogether l r ls rs a t tails) FZ =
  MkLockstepSite (transitionAction l) (transitionAction r)
    (MkLocatedActionOccurrence _ _ NoTransitions l ls Refl Refl)
    (MkLocatedActionOccurrence _ _ NoTransitions r rs Refl Refl)
    Refl Refl a t Refl Refl
lockstepReadSite (NativeTogether l r ls rs a t tails) (FS p) = case lockstepReadSite tails p of
  MkLockstepSite la ra
    (MkLocatedActionOccurrence lb le lp lt lr llabel lsplit)
    (MkLocatedActionOccurrence rb re rp rt rr rlabel rsplit)
    lo ro labels tags before after =>
      MkLockstepSite la ra
        (MkLocatedActionOccurrence lb le (MoreTransitions l lp) lt lr llabel (cong (MoreTransitions l) lsplit))
        (MkLocatedActionOccurrence rb re (MoreTransitions r rp) rt rr rlabel (cong (MoreTransitions r) rsplit))
        (cong S lo) (cong S ro) labels tags before after

||| Read the right native occurrence at the actual ordinal of an arbitrary
||| source occurrence. Same-slot payload uniqueness identifies observations,
||| not either side's transition proof or prefix decomposition.
export
0 lockstepOccurrenceImage :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  NativeLockstep left right ->
  {a : Action name key value world error} -> (hit : LocatedActionOccurrence a left) ->
  MacroImage name key world error value id id {source = left} {target = right} hit
lockstepOccurrenceImage {left} {right} paired {a} hit = case r221OccurrenceFin left hit of
  (point ** exact) => case lockstepReadSite paired point of
    MkLockstepSite ll rl sampled arrived lAt rAt label tag _ _ =>
      case r221SameSlotPayload left sampled hit (trans lAt exact) of
        src => MkMacroImage rl arrived
          (trans (sym label) (trans (cong Builtin.fst src) (sym (macroActionIdentity a))))
          (trans rAt exact) (trans (sym tag) (cong Builtin.snd src))

||| A zero-displacement, identity-name map between the two native runs;
||| both images really select an occurrence on the other trace.
export
0 lockstepOccurrenceTransport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  NativeLockstep left right ->
  MacroOccurrenceTransport name key world error value identityNameBijection identityNameBijection left right
lockstepOccurrenceTransport paired = MkMacroOccurrenceTransport
  (lockstepOccurrenceImage paired) (lockstepOccurrenceImage (lockstepSym paired))

||| The endpoint is the last of the equal actual cut states.
export
0 lockstepEndpoint :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  NativeLockstep left right -> leftEnd = rightEnd
lockstepEndpoint NativeTogetherEnd = Refl
lockstepEndpoint (NativeTogether l r ls rs a t tails) = lockstepEndpoint tails

||| Root-role matches are about a literal input and its actual pre-state.
||| No renaming is applied here, even if the outer macro renames births.
export
0 lockstepRootStep :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, next : SystemState name key value world error} ->
  {l, r : Transition first next} -> transitionAction l = transitionAction r ->
  RootOrchestrationStep nameEq l -> RootOrchestrationStep nameEq r
lockstepRootStep a (RootInsertStep isInsert) = RootInsertStep (trans (sym a) isInsert)
lockstepRootStep {nameEq} {r} a (RootRetireStep {n} f found root isRetire) =
  RootRetireStep {nameEq} {transition = r} {n} f found root (trans (sym a) isRetire)
lockstepRootStep {nameEq} {r} a (RootRemoveStep {n} f found root isRemove) =
  RootRemoveStep {nameEq} {transition = r} {n} f found root (trans (sym a) isRemove)

||| Retarget just the right side of a literal external match. Internal edges
||| are skipped on the actual reached trace only if the corresponding edge
||| is internal at the common prestate. Matched external labels stay literal.
export
0 lockstepLiteralRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} ->
  {otherFirst, otherEnd, first, leftEnd, rightEnd : SystemState name key value world error} ->
  {other : Transitions otherFirst otherEnd} -> {left : Transitions first leftEnd} ->
  {right : Transitions first rightEnd} ->
  NativeLockstep left right -> SameExternalOrchestration nameEq other left ->
  SameExternalOrchestration nameEq other right
lockstepLiteralRight NativeTogetherEnd SameExternalOrchestrationEnd = SameExternalOrchestrationEnd
lockstepLiteralRight paired (SkipLeftInternal edge rest internal later) =
  SkipLeftInternal edge rest internal (lockstepLiteralRight paired later)
lockstepLiteralRight (NativeTogether l r ls rs a t tails) (SkipRightInternal _ _ internal later) =
  SkipRightInternal r rs (\found => internal (lockstepRootStep {l = r} {r = l} (sym a) found))
    (lockstepLiteralRight tails later)
lockstepLiteralRight (NativeTogether l r ls rs a t tails)
  (MatchExternalInput label edge rest root _ _ pairedRoot al ar later) =
    MatchExternalInput label edge rest root r rs (lockstepRootStep a pairedRoot)
      al (trans (sym a) ar) (lockstepLiteralRight tails later)

||| The lockstep is a genuine identity-coordinate boundary, distinguishable
||| from reflexivity on one native trace: its right trace is a different
||| argument, with its own occurrences and literal external matching.
export
0 lockstepMacroBoundary :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  NativeLockstep left right ->
  MacroBoundaryKernel name key world error value nameEq keyEq
    identityNameBijection identityNameBijection left right
lockstepMacroBoundary {name} {key} {world} {error} {value} nameEq keyEq {leftEnd} {left} paired = MkMacroBoundaryKernel
  (lockstepOccurrenceTransport paired)
  (lockstepLiteralRight paired (macroEdgeLiteralInputs (macroBoundaryIdentity nameEq keyEq left)))
  (replace {p = SystemEquivalentByRenaming name key world error value nameEq keyEq identityNameBijection leftEnd}
    (lockstepEndpoint paired) (macroEndpointIdentity nameEq keyEq leftEnd))
