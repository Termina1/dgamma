module DGamma.R248DeleteUniqueLookup

import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionGenerationUnique
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Native generation removal erases its unique current entry. The
||| uniqueness premise is necessary because delete removes just one row.
public export
0 r248DeleteUniqueLookup :
  {name : Type} -> (nameEq : DecEq name) -> (selected : name) ->
  (live : GenerationEnvironment name) -> GenerationEnvironmentNamesUnique live ->
  lookupCurrentGeneration @{nameEq} selected (deleteCurrentGeneration @{nameEq} selected live) = Nothing
r248DeleteUniqueLookup nameEq selected [] UniqueNil = Refl
r248DeleteUniqueLookup {name} nameEq selected ((candidate, stamp) :: rest) (UniqueCons fresh unique) =
  removeHead (decEq @{nameEq} selected candidate) Refl
  where
    0 absentLookup : (rows : GenerationEnvironment name) ->
      Not (Elem selected (generationEnvironmentNames rows)) -> lookupCurrentGeneration @{nameEq} selected rows = Nothing
    absentLookup [] absent = Refl
    absentLookup ((n, generation) :: tail) absent = checkHead (decEq @{nameEq} selected n) Refl
      where
        0 checkHead : (observed : Dec (selected = n)) -> decEq @{nameEq} selected n = observed ->
          lookupCurrentGeneration @{nameEq} selected ((n, generation) :: tail) = Nothing
        checkHead (Yes same) exact = void (absent (replace {p = \x => Elem x (n :: generationEnvironmentNames tail)} (sym same) Here))
        checkHead (No different) exact = rewrite exact in absentLookup tail (\there => absent (There there))

    0 removeHead : (observed : Dec (selected = candidate)) -> decEq @{nameEq} selected candidate = observed ->
      lookupCurrentGeneration @{nameEq} selected (deleteCurrentGeneration @{nameEq} selected ((candidate, stamp) :: rest)) = Nothing
    removeHead (Yes same) exact = case same of
      Refl => rewrite exact in absentLookup rest fresh
    removeHead (No different) exact = rewrite exact in rewrite exact in
      r248DeleteUniqueLookup nameEq selected rest unique
