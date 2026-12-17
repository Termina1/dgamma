module DGamma.CP5L3R42MarkRetired

%default total
%unbound_implicits off

||| Retire affects the current entry only, preserving all its other coordinates.
public export
l3r42MarkRetired : {payload : Type} -> Maybe (payload, Bool) -> Maybe (payload, Bool)
l3r42MarkRetired Nothing = Nothing
l3r42MarkRetired (Just (current, _)) = Just (current, True)
