module DGamma.L2R108RelocationStart

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R108OriginalCells
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108PacketCutGuards
import DGamma.L2R108EarlyRoot
import DGamma.L2R108RestoredChildAt

%default total
%unbound_implicits off

||| The complete reached two-edge start of this particular physical move.
public export
record RelocationStart {name, key, world, error : Type} {value : key -> Type}
    (ne : DecEq name) (ke : DecEq key) (owner, child, root : name) (moving : Component key value world error)
    {0 a, z : SystemState name key value world error} {0 core : Transitions a z} {0 ordinal : Nat}
    (cut : PhysicalCut core ordinal) (0 prior : DGamma.CP3.AvailabilityTrace name key world error value core) where
  constructor ReachedRelocationStart
  originalCells : OriginalCells owner child (cutSuffix cut)
  originalChecks : OriginalCheckedCells owner child (cutSuffix cut)
  0 guards : PacketCutGuards ne ke owner child root moving cut prior
  earlyRoot : EarlyRoot ne ke root moving (cutState cut)
  childAtRoot : RestoredChildAt owner child root moving ne ke (cutSuffix cut) earlyRoot
