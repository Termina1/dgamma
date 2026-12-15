module DGamma.CP5L3R14CrossedProtocol

import DGamma.CP3
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14VoidKeyProtocol

%default total
%unbound_implicits off

||| The one common executable protocol used on both original tapes.
public export
l3r14CrossedProtocol : RegistrationProtocol Void (const Unit) Unit Void
l3r14CrossedProtocol = l3r14VoidKeyProtocol l3r14CrossedRankRows l3r14CrossedCatalog l3r14CrossedRankGraph
