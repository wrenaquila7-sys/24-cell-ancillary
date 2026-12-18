import QPNamedA
import CountAll

/-!
# The scalar inequality of Li (7.3), row II

We specialize Li's `countInputs` and `Marked.row` with `PriceII.floor`.
-/

noncomputable section
namespace LiLeanCheck
open Finset D4 D4.Tuple

variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- Li's own scalar marked inequality (7.3) II, E > .13559 + (1 − n)(−.155143), for any realized
configuration under the same hypotheses (Li's chain countInputs → Payload.rows → Marked.row). -/
theorem scalarRow {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    0.13559 + (1 - norm2 Q a) * (-0.155143) < energy P t := by
  have inp := D4.Tuple.countInputs H.phys
  have s := inp.marked P Q rfl H.disj H.card24 H.card54
  have pp := H.phys.sub (subset_union_left (s₁:=P) (s₂:=Q))
  obtain ⟨u, unit, ht⟩ := pp
  have pos : Short.Positive P t := by rw [ht]; exact Physical.zonal_pos P u unit
  have dg : ∀ i ∈ P, t i i = 1 := by
    intro i hi; rw [ht]; simp only [real_inner_self_eq_norm_sq, unit i hi, one_pow]
  have lb : ∀ i ∈ P, ∀ j ∈ P, -1 ≤ t i j := by
    intro i hi j hj
    have z := abs_real_inner_le_norm (u i) (u j)
    rw [unit i hi, unit j hj, one_mul] at z
    rw [ht]; exact (abs_le.mp z).1
  have row := Marked.row (s.rows Costs.gainII) (Short.PriceII.floor pos H.card24 dg lb)
  obtain ⟨ma, mb⟩ := sumBound H.card54 H.norm
  have mb' : (∑ j ∈ Q, a j)^2 - norm2 Q a ≤ 7.34847^2 - 1 := by nlinarith only [mb, H.norm]
  exact row a H.card24 H.card54 H.marks H.norm ma mb' H.inner H.aux H.mixed

#print axioms scalarRow
end LiLeanCheck
