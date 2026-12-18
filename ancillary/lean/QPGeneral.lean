import CountForms

/-!
# Summation for (Q) and (P)

For any `Marked.Data` satisfying Li's `Marked.Signs` we derive

  (Q)  Σ_I price I − n·Σ_I V I + G_* ≤ 92 e₃ + 10626 e₄ + 276 M (η+eA) + 12 (M²−1)(ζ+eB)

with G_* = Σ_T (e₃ − W T)/22. Here W is the left side of `Angular.Signs.triple`.
Dropping G_* gives (P). The pair sign is used separately in `pairSum`.
-/

noncomputable section
namespace LiLeanCheck
open Finset D4

variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- Li's pure triple expression: the quantity bounded by e₃ in `Angular.Signs.triple`. -/
def W (d : Angular.Pure ι) (T : Finset ι) : ℝ :=
  22*d.K₃ T + (∑ I ∈ T.powersetCard 2, (d.K₂ I + d.price I)) + 462*d.face T + d.F T

/-- G_* = Σ_{T ⊆ P, |T| = 3} (e₃ − W T) / 22. -/
def Gstar (P : Finset ι) (d : Angular.Pure ι) (e₃ : ℝ) : ℝ :=
  (∑ T ∈ P.powersetCard 3, (e₃ - W d T)) / 22

theorem Gstar_nonneg {P : Finset ι} {d : Angular.Pure ι} {e₃ e₄ : ℝ}
    (h : Angular.Signs P d e₃ e₄) : 0 ≤ Gstar P d e₃ := by
  unfold Gstar
  refine div_nonneg (sum_nonneg fun T hT => ?_) (by norm_num)
  have z := h.triple T hT
  unfold W
  linarith only [z]

/-- Li's `pureCost`, keeping the triple slack G_* instead of discarding it. -/
theorem pureCostQ {P : Finset ι} {d : Angular.Pure ι} {e₃ e₄ : ℝ}
    (n : P.card = 24) (h : Angular.Signs P d e₃ e₄) :
    Angular.pureSum P d + (∑ I ∈ P.powersetCard 2, d.price I) + Gstar P d e₃ ≤
      92*e₃ + 10626*e₄ := by
  have b := sum_le_sum h.quartet
  have sW : (∑ T ∈ P.powersetCard 3, W d T) =
      22*(∑ T ∈ P.powersetCard 3, d.K₃ T) + 22*(∑ I ∈ P.powersetCard 2, d.K₂ I) +
      22*(∑ I ∈ P.powersetCard 2, d.price I) + 462*(∑ T ∈ P.powersetCard 3, d.face T) +
      (∑ T ∈ P.powersetCard 3, d.F T) := by
    simp only [W, sum_add_distrib, ← mul_sum, Incidence.unweighted P 2, n]
    norm_num
    ring
  have sE : (∑ T ∈ P.powersetCard 3, (e₃ - W d T)) =
      2024*e₃ - ∑ T ∈ P.powersetCard 3, W d T := by
    rw [sum_sub_distrib, sum_const, Angular.card₃ n, nsmul_eq_mul]
    norm_num
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul,
    Incidence.unweighted P 3, Angular.card₄ n, n] at b
  norm_num at b
  unfold Gstar Angular.pureSum
  rw [sE, sW]
  linarith only [b]

/-- The two scalar premises of `Marked.sumA` / `Marked.sumB` from |Q| ≤ 54 and n ≤ 1. -/
theorem marksBound {Q : Finset ι} {a : ι → ℝ} (qc : Q.card ≤ 54) (nm : norm2 Q a ≤ 1) :
    (∑ j ∈ Q, a j) ≤ Marked.M ∧ (∑ j ∈ Q, a j)^2 - norm2 Q a ≤ Marked.M^2 - 1 := by
  obtain ⟨ma, mb⟩ := sumBound qc nm
  refine ⟨by unfold Marked.M; exact ma, ?_⟩
  unfold Marked.M
  nlinarith only [mb, nm]

/-- (Q) for any data satisfying Li's `Marked.Signs`. -/
theorem Q_general {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} {d : Marked.Data ι}
    {v : ℝ → ℝ}
    (n : P.card = 24) (qc : Q.card ≤ 54) (pos : ∀ j ∈ Q, 0 ≤ a j) (nm : norm2 Q a ≤ 1)
    (h : Marked.Signs P Q t a d v) :
    (∑ I ∈ P.powersetCard 2, d.price I) - norm2 Q a * (∑ I ∈ P.powersetCard 2, d.V I)
      + Gstar P d.toPure d.e₃ ≤
      92*d.e₃ + 10626*d.e₄ + 276*Marked.M*(d.η+d.eA) + 12*(Marked.M^2-1)*(d.ζ+d.eB) := by
  obtain ⟨ma, mb⟩ := marksBound qc nm
  have A := Marked.sumA n pos ma h
  have B := Marked.sumB n pos mb h
  have C := pureCostQ n h.pure
  have D := h.positive
  linarith only [A, B, C, D]

/-- (P) for any data satisfying Li's `Marked.Signs`. -/
theorem P_general {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} {d : Marked.Data ι}
    {v : ℝ → ℝ}
    (n : P.card = 24) (qc : Q.card ≤ 54) (pos : ∀ j ∈ Q, 0 ≤ a j) (nm : norm2 Q a ≤ 1)
    (h : Marked.Signs P Q t a d v) :
    (∑ I ∈ P.powersetCard 2, d.price I) - norm2 Q a * (∑ I ∈ P.powersetCard 2, d.V I) ≤
      92*d.e₃ + 10626*d.e₄ + 276*Marked.M*(d.η+d.eA) + 12*(Marked.M^2-1)*(d.ζ+d.eB) := by
  have q := Q_general n qc pos nm h
  have g := Gstar_nonneg h.pure
  linarith only [q, g]

/-- The summed pair sign: Σ_I (price − V) ≥ 276·(Mη + (M²−1)ζ/23 + L/276 − e₂) − E. -/
theorem pairSum {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} {d : Marked.Data ι}
    {v : ℝ → ℝ} (n : P.card = 24) (h : Marked.Signs P Q t a d v) :
    276*(Marked.M*d.η + (Marked.M^2-1)*d.ζ/23 + d.L/276 - d.e₂) - energy P t ≤
      (∑ I ∈ P.powersetCard 2, d.price I) - (∑ I ∈ P.powersetCard 2, d.V I) := by
  have g := Angular.pairCost n d.price (fun i j => d.V {i,j}) _ h.pair
  rw [Incidence.sumPairs] at g
  linarith only [g]

#print axioms Gstar_nonneg
#print axioms pureCostQ
#print axioms marksBound
#print axioms Q_general
#print axioms P_general
#print axioms pairSum
end LiLeanCheck
