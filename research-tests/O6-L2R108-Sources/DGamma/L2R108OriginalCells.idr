module DGamma.L2R108OriginalCells

import DGamma.Calculus
import DGamma.L2R93PacketSlot
import DGamma.L2R108ChosenCell

%default total
%unbound_implicits off

||| Flat cells of the actual old tape, including all six witnessed states.
||| Every edge is retained verbatim; neither states nor dictionaries are replaced.
public export
data OriginalCells : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (owner, child : name) -> {0 a, z : SystemState name key value world error} -> Transitions a z -> Type where
  FiveCells : {0 name, key, world, error : Type} -> {0 value : key -> Type} -> {0 owner, child : name} ->
    (a, born, opened, finished, retired, z : SystemState name key value world error) ->
    (insertEdge : Transition a born) -> (beginEdge : Transition born opened) ->
    (finishEdge : Transition opened finished) -> (retireEdge : Transition finished retired) ->
    (removeEdge : Transition retired z) ->
    ChosenCell owner child ChildBirth insertEdge -> ChosenCell owner child OwnerBegin beginEdge ->
    ChosenCell owner child OwnerFinish finishEdge -> ChosenCell owner child ChildRetire retireEdge ->
    ChosenCell owner child ChildRemove removeEdge -> OriginalCells owner child
      (MoreTransitions insertEdge (MoreTransitions beginEdge (MoreTransitions finishEdge
        (MoreTransitions retireEdge (MoreTransitions removeEdge NoTransitions)))))
