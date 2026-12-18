import QPGeneral
import CountPointwise

/-!
# Row II for any checked face

Following `Row.Check.cert` in CountRows.lean, `secondSigns` uses the canonical kernel and
`second.prices f t`. The face `f` and its check `second.Check f` are parameters.
QPNamed.lean supplies the named face `face faceII` and its proof.
-/

noncomputable section
namespace LiLeanCheck
open Finset D4 D4.Tuple
open Spin.Sparse (table14 pass14)

variable {ι : Type*} [DecidableEq ι]
set_option linter.unusedSectionVars false

/-- The explicit marked data of row II at marks `a`, exactly as constructed in `Row.Check.cert`. -/
def secondData [Nonempty ι] (f : Face) (Q : Finset ι) (t : ι → ι → ℝ) (a : ι → ℝ) : Marked.Data ι :=
  Forms.marked (second.u.instantiate (Kernel.canonical second.bank table14 t) Q t a)
    (second.prices f t) a

/-- The hypotheses of the marked inequality, in the form of Li v2 §7.6. -/
structure Hyp (P Q : Finset ι) (t : ι → ι → ℝ) (a : ι → ℝ) : Prop where
  phys : Physical.Realized (P ∪ Q) t
  disj : Disjoint P Q
  card24 : P.card = 24
  card54 : Q.card ≤ 54
  marks : ∀ j ∈ Q, 0 ≤ a j ∧ a j ≤ 1
  norm : norm2 Q a ≤ 1
  inner : between P t 0.514846
  aux : between Q t (3/4)
  mixed : ∀ i ∈ P, ∀ j ∈ Q, t i j ≤ (1 - a j)*0.70741 + a j*0.59407

theorem secondSigns [Nonempty ι] {f : Face} (row : second.Check f)
    {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    Marked.Signs P Q t a (secondData f Q t a) Short.PriceII.V := by
  have phys := H.phys
  have d := H.disj
  have ok := H.marks
  have cp : between P t second.u.c := H.inner
  have cq := H.aux
  have mix : ∀ i ∈ P, ∀ j ∈ Q, t i j ≤ (1 - a j)*second.u.b₀ + a j*second.u.b₁ := H.mixed
  let K := Kernel.canonical second.bank table14 t
  let p := second.u.instantiate K Q t a
  have hm := markedUses (t:=t) d second.u second.bank table14 second.pay a second.valid pass14
  have pp := phys.sub (subset_union_left (s₁:=P) (s₂:=Q))
  have g := second.u.good phys (Kernel.canonical_mixed second.valid pass14 phys) ok
  have r : Forms.MarkSigns P Q t a (Forms.marked p (second.prices f t) a) second.v := by
    refine ⟨hm.angular pp cp row.third row.fourth,?_,second.positive.1,second.positive.2,?_,?_,?_⟩
    · exact fun _ _ _ _ ij => price_eq second.v phys ij
    · intro i hi j hj ij
      change price second.v t {i,j} +
          (Marked.M*second.η + (Marked.M^2-1)*second.ζ/23 + second.L/276 - 0)
        ≤ price second.pay t {i,j} + excess t i j
      rw [price_eq _ phys ij,price_eq _ phys ij,sub_zero,actualExcess ij]
      exact second.pair _ (pp.floor hi hj) (cp _ hi _ hj ij)
    · exact fun _ hI _ he => second.u.mixedACert second.valid pass14 phys d ok cp mix row.left hI he
    · exact fun _ hi _ hJ => second.u.mixedBCert second.valid pass14 phys ok cq mix row.right hi hJ
  exact Forms.toMarked H.card24 d (fun e he => (ok e he).1) g r

/-- The scalar fields of the explicit data are Li's row-II constants (definitional). -/
theorem secondData_consts [Nonempty ι] (f : Face) (Q : Finset ι) (t : ι → ι → ℝ) (a : ι → ℝ) :
    (secondData f Q t a).η = EdgeII.η ∧ (secondData f Q t a).ζ = EdgeII.ζ ∧
    (secondData f Q t a).L = EdgeII.L ∧ (secondData f Q t a).e₂ = 0 ∧
    (secondData f Q t a).e₃ = EdgeII.e₃ ∧ (secondData f Q t a).e₄ = Costs.feeII ∧
    (secondData f Q t a).eA = EdgeII.eA ∧ (secondData f Q t a).eB = EdgeII.eB :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The pair functions of the explicit data are Li's two edge prices (definitional). -/
theorem secondData_prices [Nonempty ι] (f : Face) (Q : Finset ι) (t : ι → ι → ℝ) (a : ι → ℝ) :
    (secondData f Q t a).price = price EdgeII.price t ∧
    (secondData f Q t a).V = price Short.PriceII.V t :=
  ⟨rfl, rfl⟩

/-- The explicit right side of (Q) and (P), with Li's row-II constants. -/
def rhs : ℝ :=
  92*EdgeII.e₃ + 10626*Costs.feeII + 276*Marked.M*(EdgeII.η+EdgeII.eA) +
    12*(Marked.M^2-1)*(EdgeII.ζ+EdgeII.eB)

theorem rhs_bounds : 0.000358517814388 < rhs ∧ rhs < 0.000358517814389 := by
  norm_num [rhs, EdgeII.e₃, Costs.feeII, Marked.M, EdgeII.η, EdgeII.eA, EdgeII.ζ, EdgeII.eB]

theorem rhs_lt : rhs < 0.000358518 := by
  norm_num [rhs, EdgeII.e₃, Costs.feeII, Marked.M, EdgeII.η, EdgeII.eA, EdgeII.ζ, EdgeII.eB]

/-- (Q) for row II with any checked face f. -/
theorem Q_face [Nonempty ι] {f : Face} (row : second.Check f)
    {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    (∑ I ∈ P.powersetCard 2, price EdgeII.price t I)
      - norm2 Q a * (∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I)
      + Gstar P (secondData f Q t a).toPure EdgeII.e₃ ≤ rhs :=
  Q_general H.card24 H.card54 (fun j hj => (H.marks j hj).1) H.norm (secondSigns row H)

/-- (P) for row II with any checked face f. -/
theorem P_face [Nonempty ι] {f : Face} (row : second.Check f)
    {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    (∑ I ∈ P.powersetCard 2, price EdgeII.price t I)
      - norm2 Q a * (∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I) ≤ rhs :=
  P_general H.card24 H.card54 (fun j hj => (H.marks j hj).1) H.norm (secondSigns row H)

theorem Gstar_face_nonneg [Nonempty ι] {f : Face} (row : second.Check f)
    {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    0 ≤ Gstar P (secondData f Q t a).toPure EdgeII.e₃ :=
  Gstar_nonneg (secondSigns row H).pure

/-- The sums over unordered pairs as halves of the ordered double sums. -/
theorem pairs_as_double {S : Finset ι} {t : ι → ι → ℝ} (h : Physical.Realized S t) (g : ℝ → ℝ) :
    (∑ I ∈ S.powersetCard 2, price g t I) = (∑ i ∈ S, ∑ j ∈ S.erase i, g (t i j)) / 2 := by
  have e := Incidence.sumPairs S (price g t)
  have z : (∑ i ∈ S, ∑ j ∈ S.erase i, price g t {i,j}) = ∑ i ∈ S, ∑ j ∈ S.erase i, g (t i j) :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => price_eq g h (mem_erase.mp hj).1.symm
  rw [z] at e
  linarith only [e]

/-- Second univariate input: Σ(R − V) over inner pairs ≥ .135949 − E (summed pair sign). -/
theorem PY_face [Nonempty ι] {f : Face} (row : second.Check f)
    {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a) :
    0.135949 - energy P t ≤
      (∑ I ∈ P.powersetCard 2, price EdgeII.price t I)
        - (∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I) := by
  have s := pairSum H.card24 (secondSigns row H)
  obtain ⟨hη, hζ, hL, h2, -, -, -, -⟩ := secondData_consts f Q t a
  obtain ⟨hp, hv⟩ := secondData_prices f Q t a
  rw [hη, hζ, hL, h2, hp, hv] at s
  have c : (0.135949:ℝ) ≤
      276*(Marked.M*EdgeII.η + (Marked.M^2-1)*EdgeII.ζ/23 + EdgeII.L/276 - 0) := by
    norm_num [Marked.M, EdgeII.η, EdgeII.ζ, EdgeII.L]
  linarith only [c, s]

/-- Third univariate input: Σ V over inner pairs ≥ −.155143 (Li's `PriceII.floor`). -/
theorem Y_lower {P : Finset ι} {t : ι → ι → ℝ}
    (phys : Physical.Realized P t) (n : P.card = 24) (cap : between P t 0.514846) :
    -0.155143 ≤ ∑ I ∈ P.powersetCard 2, price Short.PriceII.V t I := by
  have phys' := phys
  obtain ⟨u, unit, ht⟩ := phys'
  have pos : Short.Positive P t := by rw [ht]; exact Physical.zonal_pos P u unit
  have diag : ∀ i ∈ P, t i i = 1 := by
    intro i hi; rw [ht]; simp only [real_inner_self_eq_norm_sq, unit i hi, one_pow]
  have lo : ∀ i ∈ P, ∀ j ∈ P, -1 ≤ t i j := by
    intro i hi j hj
    have z := abs_real_inner_le_norm (u i) (u j)
    rw [unit i hi, unit j hj, one_mul] at z
    rw [ht]; exact (abs_le.mp z).1
  have fl := Short.PriceII.floor pos n diag lo cap
  unfold Marked.Floor at fl
  rw [pairs_as_double phys]
  linarith only [fl]

/-- W on an actual inner triple is Li's profile expression at the three cosines. -/
theorem W_triple [Nonempty ι] {f : Face}
    {P Q : Finset ι} {t : ι → ι → ℝ} {a : ι → ℝ} (H : Hyp P Q t a)
    {i j k : ι} (hi : i ∈ P) (hj : j ∈ P) (hk : k ∈ P) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    W (secondData f Q t a).toPure {i,j,k} = second.profile.expr f (t i j) (t i k) (t j k) := by
  have pp := H.phys.sub (subset_union_left (s₁:=P) (s₂:=Q))
  have hm := markedUses (t:=t) H.disj second.u second.bank table14 second.pay a second.valid pass14
  have l1 := hm.line pp hi hj ij
  have l2 := hm.line pp hi hk ik
  have l3 := hm.line pp hj hk jk
  have c := hm.center pp hi hj hk ij ik jk
  have fe := faces_eq f pp ij ik jk
  unfold W secondData
  simp only [Forms.marked, Forms.pureGrams, Forms.pureF, Forms.threeSum ij ik jk, Row.prices]
  unfold Profile.expr
  rw [fe]
  simp only [Row.profile, markedProfile, Profile.line, Profile.center] at l1 l2 l3 c ⊢
  linarith only [l1, l2, l3, c]

#print axioms secondSigns
#print axioms rhs_bounds
#print axioms rhs_lt
#print axioms Q_face
#print axioms P_face
#print axioms Gstar_face_nonneg
#print axioms pairs_as_double
#print axioms PY_face
#print axioms Y_lower
#print axioms W_triple
end LiLeanCheck
