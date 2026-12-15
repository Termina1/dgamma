module DGamma.CP5L3R16ConfluenceCandidateRefuted

import DGamma.CP3
import DGamma.CP5L3R16CrossedCandidateAt

%default total
%unbound_implicits off

||| The authentic crossed R7 False/True instance refutes the exact frozen
||| CP3 Type at this host. This is not a refutation of paper Theorem 73.
public export
0 l3r16ConfluenceCandidateRefuted : Not (DGamma.CP3.confluenceTheorem Nat Void (const Unit) Unit Void)
l3r16ConfluenceCandidateRefuted = l3r16CrossedCandidateAt False True
