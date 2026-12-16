module DGamma.CP5L3R60GroupActor

import DGamma.Calculus
import DGamma.Core
import DGamma.CP5L3R60Forward
import DGamma.CP5L3R60Partition
import DGamma.CP5L3R60PartitionOwners
import DGamma.CP5L3R60PushForeign
import DGamma.CP5L3R60Run
import DGamma.CP5L3R60RunTransport
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Stable grouping on defined runs, with independent coordinates for
||| the exact selected and complementary subwords and a true endpoint bridge.
public export
0 l3r60GroupActor :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> TraceIndependent name key world error value keyEq whole ->
  (actor : name) -> {letters : List (L3R60Forward whole)} -> {source, target : EffectState name key value world} ->
  L3R60Run whole letters source target ->
  (selected : List (L3R60Forward whole) ** complement : List (L3R60Forward whole) **
   cut : EffectState name key value world ** finalImage : EffectState name key value world **
    (L3R60Partition actor letters selected complement,
     L3R60Run whole selected source cut, L3R60Run whole complement cut finalImage,
     EffectStateRelated keyEq finalImage target))
l3r60GroupActor nameEq keyEq independent actor {source} L3R60Nil =
  ([] ** [] ** source ** source ** (L3R60PartitionNil, L3R60Nil, L3R60Nil, reflexive (EffectStateEquivalence keyEq) source))
l3r60GroupActor nameEq keyEq independent actor (L3R60Cons head ran rest) =
  case l3r60GroupActor nameEq keyEq independent actor rest of
    (selected ** complement ** cut ** image ** (partitioned, selectedRun, complementRun, related)) =>
      case decEq @{nameEq} (forwardActor head) actor of
        Yes own => (head :: selected ** complement ** cut ** image **
          (L3R60PartitionOwn own partitioned, L3R60Cons head ran selectedRun, complementRun, related))
        No apart =>
          case l3r60PartitionOwners partitioned of
            (owners, _) => case l3r60PushForeign keyEq independent actor head apart owners ran selectedRun of
              (newCut ** foreignImage ** (grouped, foreignRan, foreignFrame)) =>
                case l3r60RunTransport keyEq foreignFrame complementRun of
                  (finalImage ** (movedComplement, finalFrame)) =>
                    (selected ** head :: complement ** newCut ** finalImage **
                      (L3R60PartitionOther apart partitioned, grouped, L3R60Cons head foreignRan movedComplement,
                        transitive (EffectStateEquivalence keyEq) finalFrame related))
