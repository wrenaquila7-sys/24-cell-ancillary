import SpherePacking

/-!
# Finite forms of Li's Proposition 2.1

For a packing of unit balls in ℝ⁴, a centre p and any finite set F of other centres, we prove

    Σ_{q ∈ F} ((√8 − |q − p|)₊ / (√8 − 2))³ ≤ 24.

The first proof establishes finite support in Li's definition of cubicCount.
The second applies the local count directly to the finite packing obtained by adjoining p to F.
-/

open Finset

namespace LiLeanCheck
open scoped Classical

theorem prop21_finite (X : Set (EuclideanSpace ℝ (Fin 4)))
    (hX : X.Pairwise fun x y => 2 ≤ dist x y) (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ X)
    (F : Finset (EuclideanSpace ℝ (Fin 4))) (hF : ∀ q ∈ F, q ∈ X ∧ q ≠ p) :
    ∑ q ∈ F, (max 0 (√8 - dist q p) / (√8 - 2)) ^ 3 ≤ 24 := by
  have h24 := (SpherePacking.proposition_2_1 X hX p hp).1
  unfold PaperStatements.cubicCount at h24
  have two : (2:ℝ) < √8 := by
    rw [show (2:ℝ) = √4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let f : EuclideanSpace ℝ (Fin 4) → ℝ := fun q =>
    if q ∈ X ∧ q ≠ p then (max 0 (√8 - dist q p) / (√8 - 2)) ^ 3 else 0
  have fnn : ∀ q, 0 ≤ f q := by
    intro q
    simp only [f]
    split_ifs
    · exact pow_nonneg (div_nonneg (le_max_left _ _) (by linarith)) 3
    · exact le_rfl
  have hP : D4.Window4.Packing X := hX
  have supp : Function.support f ⊆ (D4.Window4.patch hP p √8 : Set _) := by
    intro q hq
    rw [D4.Window4.patchSet]
    simp only [Function.mem_support, f] at hq
    split_ifs at hq with h
    · refine ⟨h.1, ?_⟩
      rw [Metric.mem_closedBall]
      by_contra hd
      push Not at hd
      apply hq
      rw [max_eq_left (by linarith)]
      simp
    · exact absurd rfl hq
  have summ : Summable f :=
    summable_of_hasFiniteSupport ((D4.Window4.patch hP p √8).finite_toSet.subset supp)
  have le := summ.sum_le_tsum F (fun q _ => fnn q)
  have eq : ∑ q ∈ F, f q = ∑ q ∈ F, (max 0 (√8 - dist q p) / (√8 - 2)) ^ 3 :=
    Finset.sum_congr rfl fun q hq => by simp only [f, if_pos (hF q hq)]
  have ts : (∑' q, f q) ≤ 24 := h24
  linarith only [le, eq, ts]

/-- The finite sum for distances d_i = |q_i − p| of finitely many other centres. -/
theorem prop21_distances (X : Set (EuclideanSpace ℝ (Fin 4)))
    (hX : X.Pairwise fun x y => 2 ≤ dist x y) (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ X)
    {n : ℕ} (q : Fin n → EuclideanSpace ℝ (Fin 4)) (inj : Function.Injective q)
    (hq : ∀ i, q i ∈ X ∧ q i ≠ p) :
    ∑ i, (max 0 (√8 - dist (q i) p) / (√8 - 2)) ^ 3 ≤ 24 := by
  have z := prop21_finite X hX p hp (Finset.univ.image q) (by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hq i)
  rwa [Finset.sum_image (fun i _ j _ h => inj h)] at z

/-- Apply Li's `D4.Global.local_count_checked` to the finite packing {p} ∪ F. -/
theorem prop21_via_local (X : Set (EuclideanSpace ℝ (Fin 4)))
    (hX : X.Pairwise fun x y => 2 ≤ dist x y) (p : EuclideanSpace ℝ (Fin 4)) (hp : p ∈ X)
    (F : Finset (EuclideanSpace ℝ (Fin 4))) (hF : ∀ q ∈ F, q ∈ X ∧ q ≠ p) :
    ∑ q ∈ F, (max 0 (√8 - dist q p) / (√8 - 2)) ^ 3 ≤ 24 := by
  classical
  have mem : ∀ x ∈ insert p F, x ∈ X := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · exact h ▸ hp
    · exact (hF x h).1
  have hs : D4.Window4.Packing ((insert p F : Finset _) : Set (EuclideanSpace ℝ (Fin 4))) := by
    intro x hx y hy hxy
    exact hX (mem x (Finset.mem_coe.mp hx)) (mem y (Finset.mem_coe.mp hy)) hxy
  have c := (D4.Global.local_count_checked hs (Finset.mem_insert_self p F)).1
  unfold D4.Physical.count at c
  have e : (insert p F).erase p = F := Finset.erase_insert (fun h => (hF p h).2 rfl)
  rw [e] at c
  simpa only [D4.Physical.weight, D4.R] using c

#print axioms prop21_via_local
#print axioms D4.Global.local_count_checked

#print axioms prop21_finite
#print axioms prop21_distances
#print axioms SpherePacking.proposition_2_1
end LiLeanCheck
