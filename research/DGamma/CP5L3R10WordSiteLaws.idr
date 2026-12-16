module DGamma.CP5L3R10WordSiteLaws

%default total
%unbound_implicits off

||| Indexed local laws for a finite checked word. The laws are proof data,
||| not a scanner or a rule for generating/editing the word.
public export
data L3R10WordSiteLaws : {entry : Type} ->
  (Nat -> entry -> Type) -> Nat -> List entry -> Type where
  L3R10WordLawsEnd : {entry : Type} -> {law : Nat -> entry -> Type} -> {start : Nat} ->
    L3R10WordSiteLaws law start []
  L3R10WordLawsNext : {entry : Type} -> {law : Nat -> entry -> Type} -> {start : Nat} ->
    {action : entry} -> {rest : List entry} ->
    law start action -> L3R10WordSiteLaws law (S start) rest -> L3R10WordSiteLaws law start (action :: rest)
