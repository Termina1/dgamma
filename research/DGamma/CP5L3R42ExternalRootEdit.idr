module DGamma.CP5L3R42ExternalRootEdit

import DGamma.Calculus
import DGamma.CP5L3R42RootEdit
import DGamma.Metatheory

%default total
%unbound_implicits off

||| Decode the literal matched action against one observed raw-key decision.
||| The external-orchestration spine, not this decoder, establishes rootness
||| and decides which actions count as external slots.
public export
l3r42ExternalRootEdit :
  {name, key, world, error : Type} -> {value : key -> Type} -> {selected : name} ->
  (action : Action name key value world error) -> Dec (selected = actionOwner action) ->
  L3R42RootEdit (Component key value world error)
l3r42ExternalRootEdit _ (No _) = KeepRoot
l3r42ExternalRootEdit (OInsert _ Root component) (Yes _) = InsertRoot component
l3r42ExternalRootEdit (OInsert _ (ChildOf _) _) (Yes _) = KeepRoot
l3r42ExternalRootEdit (ORetire _) (Yes _) = RetireRoot
l3r42ExternalRootEdit (ORemove _) (Yes _) = RemoveRoot
l3r42ExternalRootEdit (LBegin _) (Yes _) = KeepRoot
l3r42ExternalRootEdit (LAdvance _) (Yes _) = KeepRoot
l3r42ExternalRootEdit (LDivert _) (Yes _) = KeepRoot
l3r42ExternalRootEdit (LLeave _) (Yes _) = KeepRoot
l3r42ExternalRootEdit (LUnload _) (Yes _) = KeepRoot
