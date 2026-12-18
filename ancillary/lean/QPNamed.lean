import QPNamedA
import CountPassII
import CountFourthII
import CountMarkedII

/-!
# (Q) and (P) for Li's named row II

We use the face `face faceII` and the proof from Li's `Quartets.checks`.
`W_named_tables` identifies the triple polynomial with the combination of
`lineTab` and `faceTab` used in the volume certificates.
-/

noncomputable section
namespace LiLeanCheck
open Finset D4 D4.Tuple
open Spin.Sparse (table14 pass14)
open Formula Formula.Data

variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- Li's row II check with the named face `face faceII` (same term as in `Quartets.checks`). -/
theorem secondCheck : second.Check (face faceII) :=
  ⟨IIPure.purePass, Quartet.CertII.fourth, MixedII.left, MixedII.right⟩

/-- (Q) for Li's named row II data. -/
theorem Q_named [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    (∑ I ∈ P.powersetCard 2, price EdgeII.price t I)
      - norm2 Q a * (∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I)
      + Gstar P (secondData (face faceII) Q t a).toPure EdgeII.e₃ ≤ rhs :=
  Q_face secondCheck H

theorem Gstar_named_nonneg [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ}
    (H : Hyp P Q t a) :
    0 ≤ Gstar P (secondData (face faceII) Q t a).toPure EdgeII.e₃ :=
  Gstar_face_nonneg secondCheck H

/-- (P) for Li's named row II data. -/
theorem P_named [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    (∑ I ∈ P.powersetCard 2, price EdgeII.price t I)
      - norm2 Q a * (∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I) ≤ rhs :=
  P_face secondCheck H

/-- (P) with explicit double sums over ordered pairs and the numerical right side. -/
theorem P_explicit [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    (∑ i ∈ P, ∑ j ∈ P.erase i, EdgeII.price (t i j)) / 2
      - norm2 Q a * ((∑ i ∈ P, ∑ j ∈ P.erase i, Short.PriceII.V (t i j)) / 2) < 0.000358518 := by
  have pp := H.phys.sub (subset_union_left (s₁:=P) (s₂:=Q))
  rw [← pairs_as_double pp, ← pairs_as_double pp]
  have h1 := P_named H
  have h2 := rhs_lt
  linarith only [h1, h2]

/-- (Q) with explicit pair double sums and G_* as in QPGeneral (Li's W on 3-subsets of P). -/
theorem Q_explicit [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    (∑ i ∈ P, ∑ j ∈ P.erase i, EdgeII.price (t i j)) / 2
      - norm2 Q a * ((∑ i ∈ P, ∑ j ∈ P.erase i, Short.PriceII.V (t i j)) / 2)
      + (∑ T ∈ P.powersetCard 3, (EdgeII.e₃ - W (secondData (face faceII) Q t a).toPure T)) / 22
      < 0.000358518 := by
  have pp := H.phys.sub (subset_union_left (s₁:=P) (s₂:=Q))
  rw [← pairs_as_double pp, ← pairs_as_double pp]
  have h1 := Q_named H
  have h2 := rhs_lt
  unfold Gstar at h1
  linarith only [h1, h2]

theorem PY_lower [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    0.135949 - energy P t ≤
      (∑ I ∈ P.powersetCard 2, price EdgeII.price t I)
        - (∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I) :=
  PY_face secondCheck H

/-- The profile expression in terms of Li's two stored tables. -/
theorem W_tables (x y z : ℝ) :
    second.profile.expr (face faceII) x y z =
      Credit.Triple.PureII.lineTab.val x y z + Credit.Triple.PureII.lineTab.val z x y +
        Credit.Triple.PureII.lineTab.val y z x +
        462 * mean Credit.Triple.PureII.faceTab.val x y z := by
  have L : Credit.Triple.PureII.lineTab.Represents (Credit.Triple.Tab.piece second.profile) :=
    Credit.Triple.PureII.lineValid Kernel.SpinII.poly_eq
  have F := Credit.Triple.PureII.faceValid
  have e : second.profile.expr (face faceII) x y z =
      Credit.Triple.Tab.piece second.profile x y z + Credit.Triple.Tab.piece second.profile z x y +
        Credit.Triple.Tab.piece second.profile y z x + 462 * mean (face faceII) x y z := by
    unfold Credit.Triple.Tab.piece Profile.expr; ring
  rw [e, ← L x y z, ← L z x y, ← L y z x]
  unfold mean
  rw [← F x y z, ← F y x z, ← F x z y, ← F z x y, ← F y z x, ← F z y x]

/-- W on an actual inner triple of the named data, in terms of the stored tables. -/
theorem W_named_tables [Nonempty ι] {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ}
    (H : Hyp P Q t a) {i j k : ι} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    W (secondData (face faceII) Q t a).toPure {i,j,k} =
      Credit.Triple.PureII.lineTab.val (t i j) (t i k) (t j k) +
        Credit.Triple.PureII.lineTab.val (t j k) (t i j) (t i k) +
        Credit.Triple.PureII.lineTab.val (t i k) (t j k) (t i j) +
        462 * mean Credit.Triple.PureII.faceTab.val (t i j) (t i k) (t j k) := by
  rw [W_triple H hi hj hk ij ik jk, W_tables]

#print axioms secondCheck
#print axioms Q_named
#print axioms Gstar_named_nonneg
#print axioms P_named
#print axioms P_explicit
#print axioms Q_explicit
#print axioms PY_lower
#print axioms W_tables
#print axioms W_named_tables
end LiLeanCheck
