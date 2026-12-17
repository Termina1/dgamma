module DGamma.R222MacroOccurrence

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R221PhysicalOccurrence
import DGamma.CP5ConfluenceRenamingCompositionSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The parent constructor is preserved; only its optional name is changed.
public export
macroRenameParent : {name : Type} -> (name -> name) -> Parent name -> Parent name
macroRenameParent f Root = Root
macroRenameParent f (ChildOf n) = ChildOf (f n)

||| Component values are preserved on the actual OInsert label.
public export
macroRenameAction : {name, key, world, error : Type} -> {value : key -> Type} ->
  (name -> name) -> Action name key value world error -> Action name key value world error
macroRenameAction f (OInsert n p c) = OInsert (f n) (macroRenameParent f p) c
macroRenameAction f (ORetire n) = ORetire (f n)
macroRenameAction f (ORemove n) = ORemove (f n)
macroRenameAction f (LBegin n) = LBegin (f n)
macroRenameAction f (LAdvance n) = LAdvance (f n)
macroRenameAction f (LDivert n) = LDivert (f n)
macroRenameAction f (LLeave n) = LLeave (f n)
macroRenameAction f (LUnload n) = LUnload (f n)

export
0 macroActionPointwise : {name, key, world, error : Type} -> {value : key -> Type} ->
  (f, g : name -> name) -> ((n : name) -> f n = g n) ->
  (a : Action name key value world error) -> macroRenameAction f a = macroRenameAction g a
macroActionPointwise f g eq (OInsert n Root c) = cong (\x => OInsert x Root c) (eq n)
macroActionPointwise f g eq (OInsert n (ChildOf p) c) =
  trans (cong (\x => OInsert x (ChildOf (f p)) c) (eq n))
    (cong (\x => OInsert (g n) (ChildOf x) c) (eq p))
macroActionPointwise f g eq (ORetire n) = cong ORetire (eq n)
macroActionPointwise f g eq (ORemove n) = cong ORemove (eq n)
macroActionPointwise f g eq (LBegin n) = cong LBegin (eq n)
macroActionPointwise f g eq (LAdvance n) = cong LAdvance (eq n)
macroActionPointwise f g eq (LDivert n) = cong LDivert (eq n)
macroActionPointwise f g eq (LLeave n) = cong LLeave (eq n)
macroActionPointwise f g eq (LUnload n) = cong LUnload (eq n)

export
0 macroActionIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  (a : Action name key value world error) -> macroRenameAction id a = a
macroActionIdentity (OInsert n Root c) = Refl
macroActionIdentity (OInsert n (ChildOf p) c) = Refl
macroActionIdentity (ORetire n) = Refl
macroActionIdentity (ORemove n) = Refl
macroActionIdentity (LBegin n) = Refl
macroActionIdentity (LAdvance n) = Refl
macroActionIdentity (LDivert n) = Refl
macroActionIdentity (LLeave n) = Refl
macroActionIdentity (LUnload n) = Refl

export
0 macroActionCompose : {name, key, world, error : Type} -> {value : key -> Type} ->
  (f, g : name -> name) -> (a : Action name key value world error) ->
  macroRenameAction g (macroRenameAction f a) = macroRenameAction (g . f) a
macroActionCompose f g (OInsert n Root c) = Refl
macroActionCompose f g (OInsert n (ChildOf p) c) = Refl
macroActionCompose f g (ORetire n) = Refl
macroActionCompose f g (ORemove n) = Refl
macroActionCompose f g (LBegin n) = Refl
macroActionCompose f g (LAdvance n) = Refl
macroActionCompose f g (LDivert n) = Refl
macroActionCompose f g (LLeave n) = Refl
macroActionCompose f g (LUnload n) = Refl

||| A directional image carries its actual located edge. The separately
||| observed label permits composition without changing any trace index.
public export
record MacroImage
  (name, key, world, error : Type) (value : key -> Type)
  (rename : name -> name) (coordinate : Nat -> Nat)
  {first, sourceFinal, targetFinal : SystemState name key value world error}
  {source : Transitions first sourceFinal} {target : Transitions first targetFinal}
  {action : Action name key value world error}
  (hit : LocatedActionOccurrence action source) where
  constructor MkMacroImage
  arrivedAction : Action name key value world error
  arrivedOccurrence : LocatedActionOccurrence arrivedAction target
  0 arrivedLabel : arrivedAction = macroRenameAction rename action
  0 arrivedOrdinal : locatedActionOrdinal arrivedOccurrence = coordinate (locatedActionOrdinal hit)
  0 arrivedTag : transitionTag (locatedTransition arrivedOccurrence) = transitionTag (locatedTransition hit)

||| Composition is at the literal common intermediate trace. The second
||| image consumes exactly the first image's actual physical occurrence.
export
0 macroComposeImage : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, m, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {middle : Transitions first m} -> {right : Transitions first r} ->
  {action : Action name key value world error} -> {hit : LocatedActionOccurrence action left} ->
  (f, g : name -> name) -> {p, q : Nat -> Nat} ->
  (toMiddle : MacroImage name key world error value f p {source = left} {target = middle} hit) ->
  (toRight : MacroImage name key world error value g q {source = middle} {target = right}
    (arrivedOccurrence toMiddle)) ->
  MacroImage name key world error value (g . f) (q . p) {source = left} {target = right} hit
macroComposeImage {action} f g {q} ab bc = MkMacroImage (arrivedAction bc) (arrivedOccurrence bc)
  (trans (arrivedLabel bc) (trans (cong (macroRenameAction g) (arrivedLabel ab)) (macroActionCompose f g action)))
  (trans (arrivedOrdinal bc) (cong q (arrivedOrdinal ab)))
  (trans (arrivedTag bc) (arrivedTag ab))

||| This is common trace transport, not an adjacent-interval swap. Two
||| certified adjacent intervals may compose to a different permutation.
public export
record MacroOccurrenceTransport
  (name, key, world, error : Type) (value : key -> Type)
  (names : NameBijection name) (coords : NameBijection Nat)
  {first, l, r : SystemState name key value world error}
  (left : Transitions first l) (right : Transitions first r) where
  constructor MkMacroOccurrenceTransport
  0 toMacroRight : {a : Action name key value world error} ->
    (hit : LocatedActionOccurrence a left) ->
    MacroImage name key world error value (renameForward names) (renameForward coords)
      {source = left} {target = right} hit
  0 toMacroLeft : {a : Action name key value world error} ->
    (hit : LocatedActionOccurrence a right) ->
    MacroImage name key world error value (renameBackward names) (renameBackward coords)
      {source = right} {target = left} hit

export
0 macroOccurrenceIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  MacroOccurrenceTransport name key world error value identityNameBijection identityNameBijection trace trace
macroOccurrenceIdentity {name} {key} {world} {error} {value} trace = MkMacroOccurrenceTransport same same
  where
    0 same : {a : Action name key value world error} -> (hit : LocatedActionOccurrence a trace) ->
      MacroImage name key world error value id id {source = trace} {target = trace} hit
    same {a} hit = MkMacroImage a hit (sym (macroActionIdentity a)) Refl Refl

export
0 macroOccurrenceCompose : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, m, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {middle : Transitions first m} -> {right : Transitions first r} ->
  (ab, bc : NameBijection name) -> (pq, qr : NameBijection Nat) ->
  (xy : MacroOccurrenceTransport name key world error value ab pq left middle) ->
  (yz : MacroOccurrenceTransport name key world error value bc qr middle right) ->
  MacroOccurrenceTransport name key world error value (composeNameBijection ab bc)
    (composeNameBijection pq qr) left right
macroOccurrenceCompose ab bc pq qr xy yz = MkMacroOccurrenceTransport
  (\hit => macroComposeImage (renameForward ab) (renameForward bc) (toMacroRight xy hit)
    (toMacroRight yz (arrivedOccurrence (toMacroRight xy hit))))
  (\hit => macroComposeImage (renameBackward bc) (renameBackward ab) (toMacroLeft yz hit)
    (toMacroLeft xy (arrivedOccurrence (toMacroLeft yz hit))))

||| Given one image in either direction and the actual image of it on the
||| way back, this proves physical/action/tag inverse coherence. It does NOT
||| identify two dependent prefix proofs intensionally.
export
0 macroReturnComparison : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {right : Transitions first r} ->
  {action : Action name key value world error} -> (hit : LocatedActionOccurrence action left) ->
  {f, g : name -> name} -> (p, q : Nat -> Nat) ->
  (inverse : (n : Nat) -> q (p n) = n) ->
  (out : MacroImage name key world error value f p {source = left} {target = right} hit) ->
  (back : MacroImage name key world error value g q {source = right} {target = left}
    (arrivedOccurrence out)) ->
  (locatedActionOrdinal (arrivedOccurrence back) = locatedActionOrdinal hit,
    (arrivedAction back, transitionTag (locatedTransition (arrivedOccurrence back))) =
      (action, transitionTag (locatedTransition hit)))
macroReturnComparison {left} {action} hit p q inverse out back = proveAt
  (trans (arrivedOrdinal back) (trans (cong q (arrivedOrdinal out)) (inverse (locatedActionOrdinal hit))))
  where
    0 proveAt : (eq : locatedActionOrdinal (arrivedOccurrence back) = locatedActionOrdinal hit) ->
      (locatedActionOrdinal (arrivedOccurrence back) = locatedActionOrdinal hit,
        (arrivedAction back, transitionTag (locatedTransition (arrivedOccurrence back))) =
          (action, transitionTag (locatedTransition hit)))
    proveAt eq = (eq, r221SameSlotPayload left (arrivedOccurrence back) hit eq)

||| Generation origins use both actual owner renaming and physical ordinal;
||| this is not the literal external root birth map.
public export
macroGenerationMap : {name : Type} -> NameBijection name -> NameBijection Nat ->
  RegistrationGenerationBijection name
macroGenerationMap names coords = MkRegistrationGenerationBijection
  (\stamp => MkRegistrationGeneration (renameForward names (generationName stamp))
    (renameForward coords (generationBirthOrdinal stamp)))
  (\stamp => MkRegistrationGeneration (renameBackward names (generationName stamp))
    (renameBackward coords (generationBirthOrdinal stamp)))
  (\(MkRegistrationGeneration n k) => cong2 MkRegistrationGeneration
    (renameLeftInverse names n) (renameLeftInverse coords k))
  (\(MkRegistrationGeneration n k) => cong2 MkRegistrationGeneration
    (renameRightInverse names n) (renameRightInverse coords k))

export
0 macroGenerationComposition : {name : Type} ->
  (n, m : NameBijection name) -> (p, q : NameBijection Nat) -> (gen : RegistrationGeneration name) ->
  (generationForward (macroGenerationMap (composeNameBijection n m) (composeNameBijection p q)) gen =
    generationForward (composeGenerationBijection (macroGenerationMap n p) (macroGenerationMap m q)) gen,
   generationBackward (macroGenerationMap (composeNameBijection n m) (composeNameBijection p q)) gen =
    generationBackward (composeGenerationBijection (macroGenerationMap n p) (macroGenerationMap m q)) gen)
macroGenerationComposition n m p q (MkRegistrationGeneration x k) = (Refl, Refl)

||| Given one authentic native birth and a directional occurrence image,
||| recover the actual typed OInsert at the returned physical coordinate.
||| Use the earlier checked label-index retargeting lemma rather than erasing
||| the component or treating the claimed coordinate as the actual birth.
export
0 macroTypedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {right : Transitions first r} ->
  {n : name} -> {parent : Parent name} -> {c : Component key value world error} ->
  (f : name -> name) -> (p : Nat -> Nat) ->
  {birth : LocatedActionOccurrence (OInsert n parent c) left} ->
  (image : MacroImage name key world error value f p {source = left} {target = right} birth) ->
  (target : LocatedActionOccurrence (OInsert (f n) (macroRenameParent f parent) c) right **
    (locatedActionOrdinal target = locatedActionOrdinal (arrivedOccurrence image),
     transitionTag (locatedTransition target) = transitionTag (locatedTransition birth),
     MkRegistrationGeneration (f n) (p (locatedActionOrdinal birth)) = locatedRegistrationGeneration target))
macroTypedBirth {right} {n} f p image = case r221RelabelLocation right (arrivedOccurrence image) (arrivedLabel image) of
  (target ** (same, tag)) => (target ** (same, trans tag (arrivedTag image),
    cong (MkRegistrationGeneration (f n)) (sym (trans same (arrivedOrdinal image)))))

export
0 macroForwardBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {right : Transitions first r} ->
  (names : NameBijection name) -> (coords : NameBijection Nat) ->
  (edge : MacroOccurrenceTransport name key world error value names coords left right) ->
  {n : name} -> {parent : Parent name} -> {c : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert n parent c) left) ->
  (target : LocatedActionOccurrence (OInsert (renameForward names n)
    (macroRenameParent (renameForward names) parent) c) right **
    (locatedActionOrdinal target = locatedActionOrdinal (arrivedOccurrence (toMacroRight edge birth)),
     transitionTag (locatedTransition target) = transitionTag (locatedTransition birth),
     generationForward (macroGenerationMap names coords) (locatedRegistrationGeneration birth) =
       locatedRegistrationGeneration target))
macroForwardBirth names coords edge birth =
  macroTypedBirth (renameForward names) (renameForward coords) (toMacroRight edge birth)

export
0 macroBackwardBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {right : Transitions first r} ->
  (names : NameBijection name) -> (coords : NameBijection Nat) ->
  (edge : MacroOccurrenceTransport name key world error value names coords left right) ->
  {n : name} -> {parent : Parent name} -> {c : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert n parent c) right) ->
  (source : LocatedActionOccurrence (OInsert (renameBackward names n)
    (macroRenameParent (renameBackward names) parent) c) left **
    (locatedActionOrdinal source = locatedActionOrdinal (arrivedOccurrence (toMacroLeft edge birth)),
     transitionTag (locatedTransition source) = transitionTag (locatedTransition birth),
     generationBackward (macroGenerationMap names coords) (locatedRegistrationGeneration birth) =
       locatedRegistrationGeneration source))
macroBackwardBirth names coords edge birth =
  macroTypedBirth (renameBackward names) (renameBackward coords) (toMacroLeft edge birth)

||| Both actually returned physical edges compare to their source site on
||| their original trace. This is obtained from the two Nat inverse laws.
export
0 macroOccurrenceInverseSites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, l, r : SystemState name key value world error} ->
  {left : Transitions first l} -> {right : Transitions first r} ->
  {names : NameBijection name} -> (coords : NameBijection Nat) ->
  (edge : MacroOccurrenceTransport name key world error value names coords left right) ->
  ({a : Action name key value world error} -> (hit : LocatedActionOccurrence a left) ->
    locatedActionOrdinal (arrivedOccurrence (toMacroLeft edge (arrivedOccurrence (toMacroRight edge hit)))) =
      locatedActionOrdinal hit,
   {a : Action name key value world error} -> (hit : LocatedActionOccurrence a right) ->
    locatedActionOrdinal (arrivedOccurrence (toMacroRight edge (arrivedOccurrence (toMacroLeft edge hit)))) =
      locatedActionOrdinal hit)
macroOccurrenceInverseSites coords edge =
  (\hit => fst (macroReturnComparison hit (renameForward coords) (renameBackward coords)
      (renameLeftInverse coords) (toMacroRight edge hit) (toMacroLeft edge (arrivedOccurrence (toMacroRight edge hit)))),
   \hit => fst (macroReturnComparison hit (renameBackward coords) (renameForward coords)
      (renameRightInverse coords) (toMacroLeft edge hit) (toMacroRight edge (arrivedOccurrence (toMacroLeft edge hit)))))
