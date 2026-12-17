module DGamma.L2R101ChildMark

%default total
%unbound_implicits off

||| What the forward proof knows about Child5, not a change to state.
public export
data ChildMark = UnreadChild | FreshChild5 | RetiredChild5
