module DGamma.CP5L3R20ForwardFromInverse

import DGamma.CP3

%default total
%unbound_implicits off

||| Read the new inverse at the actual old image, then use both inverse
||| laws to recover the new forward image. No extensionality axiom.
public export
0 l3r20ForwardFromInverse : {name : Type} -> {old, new : NameBijection name} ->
  (0 backward : (actor : name) -> renameBackward old actor = renameBackward new actor) ->
  (actor : name) -> renameForward old actor = renameForward new actor
l3r20ForwardFromInverse {old} {new} backward actor =
  trans (sym (renameRightInverse new (renameForward old actor)))
    (cong (renameForward new)
      (trans (sym (backward (renameForward old actor))) (renameLeftInverse old actor)))
