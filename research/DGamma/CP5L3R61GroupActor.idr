module DGamma.CP5L3R61GroupActor

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PartitionOwners
import DGamma.CP5L3R61PushForeign
import DGamma.CP5L3R61Run
import DGamma.CP5L3R61RunTransport
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Stable grouping on defined runs, with independent coordinates for
||| the exact selected and complementary subwords and a true endpoint bridge.
public export
0 l3r61GroupActor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> TraceIndependent name key world error value keyEq whole ->
  (actor : name) -> {letters : List (L3R61Forward whole)} -> {source, target : EffectState name key value world} ->
  L3R61Run whole letters source target ->
  (selected : List (L3R61Forward whole) ** complement : List (L3R61Forward whole) **
   cut : EffectState name key value world ** finalImage : EffectState name key value world **
    (L3R61Partition actor letters selected complement,
     L3R61Run whole selected source cut, L3R61Run whole complement cut finalImage,
     EffectStateRelated keyEq finalImage target))
l3r61GroupActor nameEq keyEq independent actor {source} L3R61Nil =
  ([] ** [] ** source ** source ** (L3R61PartitionNil, L3R61Nil, L3R61Nil, reflexive (EffectStateEquivalence keyEq) source))
l3r61GroupActor nameEq keyEq independent actor (L3R61Cons head ran rest) =
  case l3r61GroupActor nameEq keyEq independent actor rest of
    (selected ** complement ** cut ** image ** (partitioned, selectedRun, complementRun, related)) =>
      case decEq @{nameEq} (forwardActor head) actor of
        Yes own => (head :: selected ** complement ** cut ** image **
          (L3R61PartitionOwn own partitioned, L3R61Cons head ran selectedRun, complementRun, related))
        No apart =>
          case l3r61PartitionOwners partitioned of
            (owners, _) => case l3r61PushForeign keyEq independent actor head apart owners ran selectedRun of
              (newCut ** foreignImage ** (grouped, foreignRan, foreignFrame)) =>
                case l3r61RunTransport keyEq foreignFrame complementRun of
                  (finalImage ** (movedComplement, finalFrame)) =>
                    (selected ** head :: complement ** newCut ** finalImage **
                      (L3R61PartitionOther apart partitioned, grouped, L3R61Cons head foreignRan movedComplement,
                        transitive (EffectStateEquivalence keyEq) finalFrame related))
