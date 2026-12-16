module DGamma.CP5L3R48OriginalUndoPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndo
import Decidable.Equality

%default total
%unbound_implicits off

||| Two independently read original spines on the common literal component.
||| The raw name and parent transport are the supplied static ones. The two
||| tables, views, accumulators, and physical tapes are still independent.
public export
record L3R48OriginalUndoPair
  {name, key, world, error : Type} {value : key -> Type}
  {initial, endL, endR : SystemState name key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key}
  {tapeL : Transitions initial endL} {tapeR : Transitions initial endR}
  (inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR) (actor : name)
  (component : Component key value world error) (parentL : Parent name) (bitL : Bool)
  (tableL : OwnedTable key value (componentProvisions component))
  (undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component))
  (viewL : View name (dependencies (componentDependencies component))) where
  constructor MkL3R48OriginalUndoPair
  0 peerUndoParent : Parent name
  0 peerUndoBit : Bool
  0 peerUndoTable : OwnedTable key value (componentProvisions component)
  0 peerStoredUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)
  0 peerUndoView : View name (dependencies (componentDependencies component))
  0 undoPairParents : ParentRelatedBy (currentNameBijection (endpointRenaming inputs)) parentL peerUndoParent
  0 undoPairRetirement : bitL = peerUndoBit
  0 leftOriginalUndo : L3R48OriginalUndo nameEq keyEq actor tapeL component parentL bitL tableL undoL viewL
  0 rightOriginalUndo : L3R48OriginalUndo nameEq keyEq (renameForward (currentNameBijection (endpointRenaming inputs)) actor)
    tapeR component peerUndoParent peerUndoBit peerUndoTable peerStoredUndo peerUndoView
