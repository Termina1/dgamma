module DGamma.CP5L3R63QuietLetterAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Readback of one literal surviving letter at the original quiet endpoint.
||| It preserves the native occurrence and owning completed block; it does
||| not compare this letter against one from a different original.
public export
record L3R63QuietLetterAt
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, last : SystemState name key value world error} (whole : Transitions first last)
  (word : List (L3R61Forward whole)) (letter : L3R61Forward whole) where
  constructor MkL3R63QuietLetterAt
  0 quietSelected : List (L3R61Forward whole)
  0 quietComplement : List (L3R61Forward whole)
  0 quietPartition : L3R61Partition (forwardActor letter) word quietSelected quietComplement
  0 quietMember : Elem letter quietSelected
  0 quietComponent : Component key value world error
  0 quietParent : Parent name
  0 quietBit : Bool
  0 quietTable : OwnedTable key value (componentProvisions quietComponent)
  0 quietView : View name (dependencies (componentDependencies quietComponent))
  0 quietUndo : LocalState key value world (componentProvisions quietComponent) -> LocalState key value world (componentProvisions quietComponent)
  0 quietOpening : L3R60EpisodeOrigin nameEq keyEq (forwardActor letter) whole whole
  0 quietLookup : lookupFiber @{nameEq} (forwardActor letter) (registry last) =
    Just (MkFiber quietComponent quietParent quietBit quietTable (Active quietUndo quietView))
  0 quietTarget : targetMatches @{nameEq} (targetFiber @{nameEq} @{keyEq}
    (MkFiber quietComponent quietParent quietBit quietTable (Active quietUndo quietView)) (registry last)) quietView = True
  0 quietCount : length quietSelected = length (componentProgram quietComponent)
  0 quietBlock : L3R61CapturedBlock nameEq keyEq (forwardActor letter) whole (locatedActionOrdinal (episodeBegin quietOpening))
    quietComponent last (actionAfterState (episodeBegin quietOpening)) id quietUndo quietSelected
  0 quietNameDictionary : forwardNameEq letter = nameEq
  0 quietKeyDictionary : forwardKeyEq letter = keyEq
  0 quietLiteralComponent : forwardComponent letter = quietComponent
  0 quietOpeningOrdinal : locatedActionOrdinal (episodeBegin (forwardEpisode letter)) = locatedActionOrdinal (episodeBegin quietOpening)
