module DGamma.R256SelectionFailure

%default total
%unbound_implicits off

||| Distinguish the three stages of the semantic selector. The last stage
||| retains the nominated swap and the actual blocked-body location.
public export
data R256SelectionFailure : (nomination, obstruction : Type) -> Type where
  R256NoAdjacentOrder : {nomination, obstruction : Type} -> R256SelectionFailure nomination obstruction
  R256SafetyRefused : {nomination, obstruction : Type} -> nomination -> R256SelectionFailure nomination obstruction
  R256BodyRefused : {nomination, obstruction : Type} ->
    nomination -> obstruction -> R256SelectionFailure nomination obstruction
