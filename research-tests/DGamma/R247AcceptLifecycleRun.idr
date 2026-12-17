module DGamma.R247AcceptLifecycleRun

%default total
%unbound_implicits off

||| Executable check that selected lifecycle cells are not separated by
||| foreign lifecycle. Non-lifecycle cells do not close the run.
public export
r247AcceptLifecycleRun : (seen, closed : Bool) -> List (Maybe Bool) -> Bool
r247AcceptLifecycleRun seen closed [] = True
r247AcceptLifecycleRun seen closed (Nothing :: rest) = r247AcceptLifecycleRun seen closed rest
r247AcceptLifecycleRun seen closed (Just mark :: rest) = case mark of
  True => case closed of
    False => r247AcceptLifecycleRun True False rest
    True => False
  False => case seen of
    False => r247AcceptLifecycleRun False closed rest
    True => r247AcceptLifecycleRun True True rest
