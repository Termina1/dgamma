module DGamma.CP5L3R16ClosedCannotSurvive

import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| A checked parent Unload on the actual birth suffix excludes putting
||| that event in CP3's surviving-registration branch, regardless of maps.
public export
0 l3r16ClosedCannotSurvive :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> {rest : Transitions first end} ->
  {event : RegistrationEvent name key world error value} ->
  DeletedClosingRegistration event rest -> Not (SurvivingRegistration event rest)
l3r16ClosedCannotSurvive closed retained =
  excludes (survivingParentEpisodeOpen retained) (deletedParentEpisodeCloses closed)
  where
    0 excludes : {parent : name} -> {start, finish : SystemState name key value world error} ->
      {tape : Transitions start finish} ->
      NoParentUnload parent tape -> ActionOccurs (LUnload parent) tape -> Void
    excludes NoParentUnloadEnd occurrence impossible
    excludes (NoParentUnloadStep _ _ notUnload _) (ActionOccursHere _ _ exact) = notUnload exact
    excludes (NoParentUnloadStep _ _ _ further) (ActionOccursLater _ _ tail) = excludes further tail
