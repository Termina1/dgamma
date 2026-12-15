module DGamma.R254FirstPolicyIndex

%default total
%unbound_implicits off

||| First matching index in an observation word. Nat avoids depending on
||| the proof of that word's length; the physical theorem supplies the index.
public export
r254FirstPolicyIndex : {item : Type} -> (item -> Bool) -> List item -> Maybe Nat
r254FirstPolicyIndex ok [] = Nothing
r254FirstPolicyIndex ok (head :: tail) = case ok head of
  True => Just 0
  False => map S (r254FirstPolicyIndex ok tail)
