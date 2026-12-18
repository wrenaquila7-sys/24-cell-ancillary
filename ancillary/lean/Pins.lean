import CountForms
import PivotSums
import CountFloor
import CountCosts

/-!
# Definitions used in (Q) and (P)

Each theorem restates one of Li's definitions and is proved by definitional equality.
-/

open Finset
open scoped RealInnerProductSpace

namespace LiLeanCheck
variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- Realized = Gram matrix of unit vectors in R⁴ (on S). -/
theorem realized_iff (S : Finset ι) (t : ι → ι → ℝ) :
    D4.Physical.Realized S t ↔
      ∃ u : ι → EuclideanSpace ℝ (Fin 4), (∀ i ∈ S, ‖u i‖ = 1) ∧ t = fun i j => ⟪u i, u j⟫ :=
  Iff.rfl

/-- `between P t c`: every off-diagonal cosine in P is at most c. -/
theorem between_iff (P : Finset ι) (t : ι → ι → ℝ) (c : ℝ) :
    D4.between P t c ↔ ∀ i ∈ P, ∀ j ∈ P, i ≠ j → t i j ≤ c := Iff.rfl

/-- n = Σ a_e². -/
theorem norm2_eq (Q : Finset ι) (a : ι → ℝ) : D4.norm2 Q a = ∑ j ∈ Q, (a j)^2 := rfl

/-- E = Σ over unordered pairs of (t − 1/2)₊, written as half the ordered double sum. -/
theorem energy_eq (P : Finset ι) (t : ι → ι → ℝ) :
    D4.energy P t = (∑ i ∈ P, ∑ j ∈ P, (if i ≠ j ∧ 1/2 < t i j then t i j - 1/2 else 0)) / 2 := rfl

/-- The Chebyshev polynomials of the first kind and the affine change of variable. -/
theorem chebyshev_step (n : ℕ) (x : ℝ) :
    D4.Short.T (n+2) x = 2*x*D4.Short.T (n+1) x - D4.Short.T n x := rfl
theorem chebyshev_start (x : ℝ) : D4.Short.T 0 x = 1 ∧ D4.Short.T 1 x = x := ⟨rfl, rfl⟩
theorem unit_eq (c x : ℝ) : D4.Short.unit c x = 2*(x+1)/(c+1) - 1 := rfl

/-- M = 7.34847. -/
theorem M_eq : D4.Marked.M = 7.34847 := rfl

/-- Li's `Floor` for the signed price V: v₀ ≤ Σ over unordered pairs, as half the double sum. -/
theorem floor_iff (P : Finset ι) (t : ι → ι → ℝ) (v : ℝ → ℝ) (v₀ : ℝ) :
    D4.Marked.Floor P t v v₀ ↔ 2*v₀ ≤ ∑ i ∈ P, ∑ j ∈ P.erase i, v (t i j) := Iff.rfl

#print axioms realized_iff
#print axioms between_iff
#print axioms norm2_eq
#print axioms energy_eq
#print axioms chebyshev_step
#print axioms chebyshev_start
#print axioms unit_eq
#print axioms M_eq
#print axioms floor_iff
end LiLeanCheck
