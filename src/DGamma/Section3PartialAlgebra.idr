module DGamma.Section3PartialAlgebra

import DGamma.Core
import DGamma.Coeffects
import DGamma.Unified

%default total

public export
0 partialRefl : (eq : Equivalence s) -> (x : Maybe s) ->
  PartialRelated s (relation eq) x x
partialRefl eq Nothing = PartialUndefined
partialRefl eq (Just x) = PartialDefined (reflexive eq x)

public export
0 partialSym : (eq : Equivalence s) -> {0 x, y : Maybe s} ->
  PartialRelated s (relation eq) x y -> PartialRelated s (relation eq) y x
partialSym eq PartialUndefined = PartialUndefined
partialSym eq (PartialDefined xy) = PartialDefined (symmetric eq xy)

public export
0 partialTrans : (eq : Equivalence s) -> {0 x, y, z : Maybe s} ->
  PartialRelated s (relation eq) x y -> PartialRelated s (relation eq) y z ->
  PartialRelated s (relation eq) x z
partialTrans eq PartialUndefined PartialUndefined = PartialUndefined
partialTrans eq (PartialDefined xy) (PartialDefined yz) =
  PartialDefined (transitive eq xy yz)

public export
bindPartial : PartialMap s -> Maybe s -> Maybe s
bindPartial f Nothing = Nothing
bindPartial f (Just x) = f x

public export
0 bindCompose : (after, before : PartialMap s) -> (x : s) ->
  partialCompose after before x = bindPartial after (before x)
bindCompose after before x with (before x)
  _ | Nothing = Refl
  _ | Just y = Refl

public export
0 bindRelated : (eq : Equivalence s) -> {0 f, g : PartialMap s} ->
  {0 x, y : Maybe s} -> PartialMapsRelated eq f g ->
  PartialRelated s (relation eq) x y ->
  PartialRelated s (relation eq) (bindPartial f x) (bindPartial g y)
bindRelated eq fg PartialUndefined = PartialUndefined
bindRelated eq fg (PartialDefined xy) = fg xy

public export
0 composeRelated : (eq : Equivalence s) ->
  (f, f', g, g' : PartialMap s) ->
  PartialMapsRelated eq f f' -> PartialMapsRelated eq g g' ->
  PartialMapsRelated eq (partialCompose f g) (partialCompose f' g')
composeRelated eq f f' g g' ff gg {x} {y} xy =
  rewrite bindCompose f g x in rewrite bindCompose f' g' y in
  bindRelated eq ff (gg xy)

public export
0 relatedImpliesEquivalent : (eq : Equivalence s) ->
  {0 f, g : PartialMap s} -> PartialMapsRelated eq f g ->
  PartialMapsEquivalent eq f g
relatedImpliesEquivalent eq fg x = fg (reflexive eq x)

public export
0 equivalentRespects : (eq : Equivalence s) ->
  {0 f, g : PartialMap s} -> PartialMapsEquivalent eq f g ->
  PartialMapsRelated eq g g -> PartialMapsRelated eq f g
equivalentRespects eq fg gg {x} xy = partialTrans eq (fg x) (gg xy)

public export
0 commuteSym : (eq : Equivalence s) -> {0 f, g : PartialMap s} ->
  PartialCommute eq f g -> PartialCommute eq g f
commuteSym eq fg x = partialSym eq (fg x)

public export
0 identityCommutes : (eq : Equivalence s) -> (f : PartialMap s) ->
  PartialCommute eq DGamma.Unified.partialIdentity f
identityCommutes eq f x with (f x)
  _ | Nothing = PartialUndefined
  _ | Just y = PartialDefined (reflexive eq y)

public export
0 nowhereCommutes : (eq : Equivalence s) -> (f : PartialMap s) ->
  PartialCommute eq (\_ => Nothing) f
nowhereCommutes eq f x with (f x)
  _ | Nothing = PartialUndefined
  _ | Just _ = PartialUndefined

0 assocPartial : (f, g, h : PartialMap s) -> (x : s) ->
  partialCompose (partialCompose f g) h x =
  partialCompose f (partialCompose g h) x
assocPartial f g h x with (h x)
  _ | Nothing = Refl
  _ | Just y with (g y)
    _ | Nothing = Refl
    _ | Just z = Refl

0 afterEquivalent : (eq : Equivalence s) -> (f, g, h : PartialMap s) ->
  PartialMapsRelated eq h h -> PartialMapsEquivalent eq f g ->
  PartialMapsEquivalent eq (partialCompose h f) (partialCompose h g)
afterEquivalent eq f g h hh fg x =
  rewrite bindCompose h f x in rewrite bindCompose h g x in
  bindRelated eq hh (fg x)

0 beforeEquivalent : (eq : Equivalence s) -> (f, g, h : PartialMap s) ->
  PartialMapsEquivalent eq f g ->
  PartialMapsEquivalent eq (partialCompose f h) (partialCompose g h)
beforeEquivalent eq f g h fg x with (h x)
  _ | Nothing = PartialUndefined
  _ | Just y = fg y

||| Lemma 18(1), the composition step on one side of the diagram.
public export
0 composeCommutes : (eq : Equivalence s) -> (f, g, h : PartialMap s) ->
  PartialMapsRelated eq f f -> PartialCommute eq f h -> PartialCommute eq g h ->
  PartialCommute eq (partialCompose f g) h
composeCommutes eq f g h ff fh gh x =
  rewrite assocPartial f g h x in
  rewrite sym (assocPartial h f g x) in
  partialTrans eq
    (afterEquivalent eq (partialCompose g h) (partialCompose h g) f ff gh x)
    (rewrite sym (assocPartial f h g x) in
      beforeEquivalent eq (partialCompose f h) (partialCompose h f) g fh x)
