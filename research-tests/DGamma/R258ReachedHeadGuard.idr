module DGamma.R258ReachedHeadGuard

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258BodyHead
import DGamma.R258ClassifyBlockHead
import DGamma.R258EmptyPriorHead
import DGamma.R258RootCursor
import DGamma.R258BundleHeadMember
import DGamma.R258BundleHeadOnTape
import DGamma.R258IdentifyBundleBirth
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a supplied located block on exactly the current cursor. Only
||| a matching first forced root can pass. A refusal says nothing about
||| later roots in this bundle, or about a different containing block.
public export
0 r258ReachedHeadGuard :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {owner, root : name} -> {component : Component key value world error} -> {originalOrdinal, reachedOrdinal : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component originalOrdinal reachedOrdinal) ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet)) ->
  Maybe (AttachedBundleOccurrence name key world error value nameEq keyEq (cursorTrace (rootCursor packet))
    (OInsert root Root component) reachedOrdinal)
r258ReachedHeadGuard {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {root} {component}
    {reachedOrdinal} packet block = inspect (r258ClassifyBlockHead block) Refl
  where
    0 inspect : {body : Transitions (blockStart block) (blockEnd block)} -> R258BodyHead nameEq owner body ->
      body = blockBody block ->
      Maybe (AttachedBundleOccurrence name key world error value nameEq keyEq (cursorTrace (rootCursor packet))
        (OInsert root Root component) reachedOrdinal)
    inspect (R258BareCore _ _) _ = Nothing
    inspect (R258EmptyBundle _ _) _ = Nothing
    inspect (R258NonemptyBundle core grammar step rest ordered head) split =
      case r258EmptyPriorHead head of
        (actual ** payload ** (labelled, _, _)) => case decEq @{nameEq} actual root of
          No _ => Nothing
          Yes same => case r258BundleHeadOnTape block core step rest split
              (trans labelled (cong (\n => OInsert n Root payload) same)) of
            (hit ** physical) => Just (r258IdentifyBundleBirth packet payload hit
              (replace {p = AttachedBundleOccurrence name key world error value nameEq keyEq (cursorTrace (rootCursor packet))
                (OInsert root Root payload)} (sym physical)
                (r258BundleHeadMember block core grammar step rest ordered split
                  (trans labelled (cong (\n => OInsert n Root payload) same)))))
