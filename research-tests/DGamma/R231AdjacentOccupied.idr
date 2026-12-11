module DGamma.R231AdjacentOccupied

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5RawClosingRankSpike
import DGamma.R222MacroOccurrence
import DGamma.R221PhysicalOccurrence
import DGamma.R231OccupiedBegin
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Read all three labels from the same aligned spine. Strip a shared prefix
||| once, then use three adjacent checks with the actual dependent cut indices.
public export
0 rootBeginChildObservedImpossible :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor, child, parent : name) ->
  (rootComponent, childComponent : Component key value world error) ->
  provisionOverlap @{keyEq} (componentProvisions childComponent) (componentProvisions rootComponent) = True ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> (ordinal : Nat) ->
  rawClosingActionAt name key world error value ordinal trace = Just (OInsert root Root rootComponent) ->
  rawClosingActionAt name key world error value (S ordinal) trace = Just (LBegin actor) ->
  rawClosingActionAt name key world error value (S (S ordinal)) trace = Just (OInsert child (ChildOf parent) childComponent) -> Void
rootBeginChildObservedImpossible nameEq keyEq root actor child parent rootComponent childComponent overlaps
  _ AlignedEnd ordinal readRoot readBegin readChild = nothingIsNotJust readRoot
rootBeginChildObservedImpossible nameEq keyEq root actor child parent rootComponent childComponent overlaps
  _ (AlignedStep _ _ _ rest aligned) (S ordinal) readRoot readBegin readChild =
  rootBeginChildObservedImpossible nameEq keyEq root actor child parent rootComponent childComponent overlaps
    rest aligned ordinal readRoot readBegin readChild
rootBeginChildObservedImpossible {name} {key} {world} {error} {value}
  nameEq keyEq root actor child parent rootComponent childComponent overlaps
  _ (AlignedStep {first} {middle = one} firstLabel tagRoot checkedRoot rest aligned) Z
  readRoot readBegin readChild = case justInjective readRoot of
    Refl => remaining rest aligned readBegin readChild checkedRoot
  where
    0 remaining : {end : SystemState name key value world error} -> (tail : Transitions one end) ->
      AlignedTransitions name key world error value nameEq keyEq tail ->
      rawClosingActionAt name key world error value 0 tail = Just (LBegin actor) ->
      rawClosingActionAt name key world error value 1 tail = Just (OInsert child (ChildOf parent) childComponent) ->
      checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
        (OInsert root Root rootComponent) first = Just (tagRoot, one) -> Void
    remaining _ AlignedEnd atBegin atChild rootCheck = nothingIsNotJust atBegin
    remaining _ (AlignedStep {middle = two} beginLabel tagBegin checkedBegin next alignedNext) atBegin atChild rootCheck =
      case justInjective atBegin of Refl => lastCheck next alignedNext atChild checkedBegin
      where
        0 lastCheck : {end : SystemState name key value world error} -> (tail : Transitions two end) ->
          AlignedTransitions name key world error value nameEq keyEq tail ->
          rawClosingActionAt name key world error value 0 tail = Just (OInsert child (ChildOf parent) childComponent) ->
          checkedApplyAction {name} {key} {value} {world} {error} @{nameEq} @{keyEq}
            (LBegin actor) one = Just (tagBegin, two) -> Void
        lastCheck _ AlignedEnd atChild beginCheck = nothingIsNotJust atChild
        lastCheck _ (AlignedStep {middle = three} childLabel tagChild checkedChild _ _) atChild beginCheck =
          case justInjective atChild of
            Refl => rootBeginChildChecksImpossible nameEq keyEq root actor child parent rootComponent childComponent
              overlaps first one two three tagRoot tagBegin tagChild rootCheck beginCheck checkedChild

||| Three authenticated cuts on one trace, not just three matching labels.
public export
0 rootBeginChildLocatedImpossible :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor, child, parent : name) ->
  (rootComponent, childComponent : Component key value world error) ->
  provisionOverlap @{keyEq} (componentProvisions childComponent) (componentProvisions rootComponent) = True ->
  {initial, finalState : SystemState name key value world error} ->
  (trace : Transitions initial finalState) ->
  AlignedTransitions name key world error value nameEq keyEq trace -> (ordinal : Nat) ->
  (bornRoot : LocatedActionOccurrence (OInsert root Root rootComponent) trace) ->
  (opening : LocatedActionOccurrence (LBegin actor) trace) ->
  (bornChild : LocatedActionOccurrence (OInsert child (ChildOf parent) childComponent) trace) ->
  locatedActionOrdinal bornRoot = ordinal -> locatedActionOrdinal opening = S ordinal ->
  locatedActionOrdinal bornChild = S (S ordinal) -> Void
rootBeginChildLocatedImpossible {name} {key} {world} {error} {value}
  nameEq keyEq root actor child parent rootComponent childComponent overlaps trace aligned ordinal
  bornRoot opening bornChild rootAt beginAt childAt =
  rootBeginChildObservedImpossible nameEq keyEq root actor child parent rootComponent childComponent overlaps trace aligned ordinal
    (readAt bornRoot rootAt) (readAt opening beginAt) (readAt bornChild childAt)
  where
    0 readAt : {a : Action name key value world error} -> {at : Nat} ->
      (hit : LocatedActionOccurrence a trace) -> locatedActionOrdinal hit = at ->
      rawClosingActionAt name key world error value at trace = Just a
    readAt {a} hit located =
      trans (cong (\point => rawClosingActionAt name key world error value point trace) (sym located))
        (rawClosingActionAtLocated name key world error value trace a hit)

||| An arbitrary rename of three actual images still has these provision
||| payloads and parent constructors. The coordinate equations are essential.
public export
0 macroImagesRootBeginChildImpossible :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, actor, child, parent : name) ->
  (rootComponent, childComponent : Component key value world error) ->
  provisionOverlap @{keyEq} (componentProvisions childComponent) (componentProvisions rootComponent) = True ->
  {initial, sourceFinal, reachedFinal : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (reached : Transitions initial reachedFinal) ->
  AlignedTransitions name key world error value nameEq keyEq reached ->
  (names : NameBijection name) -> (positions : NameBijection Nat) ->
  (transport : MacroOccurrenceTransport name key world error value names positions source reached) ->
  (bornRoot : LocatedActionOccurrence (OInsert root Root rootComponent) source) ->
  (opening : LocatedActionOccurrence (LBegin actor) source) ->
  (bornChild : LocatedActionOccurrence (OInsert child (ChildOf parent) childComponent) source) ->
  (ordinal : Nat) ->
  renameForward positions (locatedActionOrdinal bornRoot) = ordinal ->
  renameForward positions (locatedActionOrdinal opening) = S ordinal ->
  renameForward positions (locatedActionOrdinal bornChild) = S (S ordinal) -> Void
macroImagesRootBeginChildImpossible {name} {key} {world} {error} {value}
  nameEq keyEq root actor child parent rootComponent childComponent overlaps source reached aligned names positions transport
  bornRoot opening bornChild ordinal atRoot atBegin atChild =
  rootBeginChildObservedImpossible nameEq keyEq (renameForward names root) (renameForward names actor)
    (renameForward names child) (renameForward names parent) rootComponent childComponent overlaps reached aligned ordinal
    (readImage (toMacroRight transport bornRoot) atRoot) (readImage (toMacroRight transport opening) atBegin)
    (readImage (toMacroRight transport bornChild) atChild)
  where
    0 readImage : {a : Action name key value world error} -> {point : Nat} ->
      {origin : LocatedActionOccurrence a source} ->
      (image : MacroImage name key world error value (renameForward names) (renameForward positions)
        {source} {target = reached} origin) -> renameForward positions (locatedActionOrdinal origin) = point ->
      rawClosingActionAt name key world error value point reached = Just (macroRenameAction (renameForward names) a)
    readImage image atPoint = trans (cong (\n => rawClosingActionAt name key world error value n reached)
      (sym (trans (arrivedOrdinal image) atPoint)))
      (trans (rawClosingActionAtLocated name key world error value reached (arrivedAction image) (arrivedOccurrence image))
        (cong Just (arrivedLabel image)))
