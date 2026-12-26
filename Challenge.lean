/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open Polynomial ComplexInnerProductSpace

namespace CrouzeixConjecture

/-- The **numerical range** `W(T)` of an operator `T` on a finite-dimensional complex Hilbert
space: the set of values `⟪x, T x⟫` over unit vectors `x`. -/
def numericalRange {n : ℕ}
    (T : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {z | ∃ x : EuclideanSpace ℂ (Fin n), ‖x‖ = 1 ∧ ⟪x, T x⟫ = z}

/--
**The `2 × 2` case (Crouzeix 2004).**

Crouzeix's conjecture holds for `2 × 2` matrices: for every operator `T` on `ℂ²` and every
polynomial `p`, $\|p(T)\| \le 2 \sup_{z \in W(T)} |p(z)|$.
-/
theorem crouzeix_conjecture.variants.two_by_two
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (p : ℂ[X]) :
    ‖aeval T p‖ ≤ 2 * sSup ((fun z => ‖p.eval z‖) '' numericalRange T) := by
  sorry

end CrouzeixConjecture
