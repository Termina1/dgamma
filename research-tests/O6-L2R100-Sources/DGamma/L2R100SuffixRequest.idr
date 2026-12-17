module DGamma.L2R100SuffixRequest

import DGamma.Calculus

%default total
%unbound_implicits off

||| Native grammar for the original post-birth continuation. The two
||| constructors describe observed requests, not a proposed second tape.
public export
data SuffixRequest : Action Nat Bool (\_ => Unit) Unit String -> RuleTag -> Type where
  SuffixRoot : (actor : Nat) -> (component : Component Bool (\_ => Unit) Unit String) ->
    SuffixRequest (OInsert actor Root component) OInsertTag
  SuffixRetire : (actor : Nat) -> SuffixRequest (ORetire actor) ORetireTag
