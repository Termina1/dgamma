module DGamma.L2R93ChildPayloadFailure

import Data.List
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Each mismatch is about one field of the actual inserted child.
public export
data ChildPayloadFailure : Component Bool (\_ => Unit) Unit String -> Type where
  NonemptyDependencies : {child : Component Bool (\_ => Unit) Unit String} ->
    (0 nonempty : Not (dependencies (componentDependencies child) = [])) -> ChildPayloadFailure child
  NonemptyDeclarations : {child : Component Bool (\_ => Unit) Unit String} ->
    (0 nonempty : Not (dependencies (componentProvisions child) = [])) -> ChildPayloadFailure child
  NonemptyProgram : {child : Component Bool (\_ => Unit) Unit String} ->
    (0 nonempty : Not (componentProgram child = [])) -> ChildPayloadFailure child
