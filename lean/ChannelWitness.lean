import ProductDensity
import Mathlib

/-! Two unital measure-and-prepare channels attaining the sharp detection
count. The preparations are diagonal mixtures on computational parity
classes. The explicit matrix-unit Kraus decomposition certifies complete
positivity. Their traces, identity action, and differing inputs are computed. -/
namespace ProductPauliWitness
open ProductPauliDensity Finset
open scoped BigOperators Matrix ComplexOrder

noncomputable section

def bitSign (b : Bool) : ℝ := if b then -1 else 1
def parity {n : ℕ} (b : Bits n) : ℝ := ∏ i, bitSign (b i)

lemma parity_values {n : ℕ} (b : Bits n) : parity b = 1 ∨ parity b = -1 := by
  unfold parity
  apply Finset.prod_induction _ (fun t : ℝ => t = 1 ∨ t = -1)
  · intro c d hc hd
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num
  · exact Or.inl rfl
  · intro i _
    cases b i <;> simp [bitSign]

lemma sum_parity {n : ℕ} (hn : 0 < n) : ∑ b : Bits n, parity b = 0 := by
  classical
  change (∑ b : Bits n, ∏ i, bitSign (b i)) = 0
  rw [← Fintype.prod_sum (f := fun _ : Fin n => bitSign)]
  simp [bitSign, Nat.ne_of_gt hn]

def weight {n : ℕ} (flip : Bool) (y b : Bits n) : ℝ :=
  (1 + bitSign flip * parity y * parity b) / (2:ℝ)^n

lemma weight_nonneg {n : ℕ} (flip : Bool) (y b : Bits n) : 0 ≤ weight flip y b := by
  unfold weight
  rcases parity_values y with h|h <;> rcases parity_values b with j|j <;>
    cases flip <;> simp [bitSign,h,j] <;> positivity

lemma weight_symmetric {n : ℕ} (flip : Bool) (y b : Bits n) :
    weight flip y b = weight flip b y := by unfold weight; ring

lemma weight_column {n : ℕ} (hn : 0 < n) (flip : Bool) (b : Bits n) :
    (∑ y, weight flip y b) = 1 := by
  classical
  simp only [weight, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_parity hn]
  simp [Bits]

lemma weight_row {n : ℕ} (hn : 0 < n) (flip : Bool) (y : Bits n) :
    (∑ b, weight flip y b) = 1 := by
  simpa only [weight_symmetric flip y] using (weight_column hn flip y)

def channel {n : ℕ} (flip : Bool) (X : Mat n) : Mat n :=
  Matrix.diagonal fun y => ∑ b, (weight flip y b : ℂ) * X b b

def kraus {n : ℕ} (flip : Bool) (y b : Bits n) : Mat n :=
  Matrix.single y b ((Real.sqrt (weight flip y b) : ℝ) : ℂ)

private lemma sqrt_product {w : ℝ} (hw : 0 ≤ w) :
    (↑(Real.sqrt w) : ℂ) * ↑(Real.sqrt w) = ↑w := by
  exact_mod_cast Real.mul_self_sqrt hw

private lemma sandwich {n : ℕ} (f : Bool) (X : Mat n) (y b i j : Bits n) :
    (kraus f y b * X * (kraus f y b)ᴴ) i j =
      if i = y ∧ j = y then (weight f y b : ℂ) * X b b else 0 := by
  classical
  unfold kraus
  rw [Matrix.conjTranspose_single]
  by_cases hi : i = y <;> by_cases hj : j = y
  · subst i; subst j
    simp only [and_self, if_true, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
      Complex.star_def, Complex.conj_ofReal]
    rw [mul_right_comm, sqrt_product (weight_nonneg f y b)]
  · simp [hi,hj,Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
  · subst j
    simp [hi, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
  · simp [hi,hj,Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]

theorem kraus_representation {n : ℕ} (f : Bool) (X : Mat n) :
    channel f X = ∑ y, ∑ b, kraus f y b * X * (kraus f y b)ᴴ := by
  classical
  ext i j
  simp only [channel, Matrix.sum_apply, sandwich]
  by_cases hij : i = j
  · subst j; simp
  · have h (y : Bits n) : ¬(i = y ∧ j = y) := fun e => hij (e.1.trans e.2.symm)
    simp [h,hij]

theorem trace_preserving {n : ℕ} (hn : 0 < n) (f : Bool) (X : Mat n) :
    (channel f X).trace = X.trace := by
  classical
  rw [channel, Matrix.trace_diagonal]
  change (∑ y, ∑ b, (weight f y b : ℂ) * X b b) = ∑ b, X b b
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, weight_column hn]
  simp

theorem unital {n : ℕ} (hn : 0 < n) (f : Bool) : channel f (1 : Mat n) = 1 := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [channel, ← Complex.ofReal_sum, weight_row hn]
  · simp [channel, hij]

private lemma adjoint_kraus {n : ℕ} (f : Bool) (y b : Bits n) :
    (kraus f y b)ᴴ = kraus f b y := by
  simp [kraus, Matrix.conjTranspose_single, weight_symmetric f y]

theorem kraus_normalized {n : ℕ} (hn : 0 < n) (f : Bool) :
    ∑ y : Bits n, ∑ b, (kraus f y b)ᴴ * kraus f y b = 1 := by
  classical
  rw [← unital hn f, kraus_representation, Finset.sum_comm]
  simp only [Matrix.mul_one, adjoint_kraus]

/-- Complex linearity of the physical channel on all input matrices. -/
def channelMap {n : ℕ} (f : Bool) : Mat n →ₗ[ℂ] Mat n where
  toFun := channel f
  map_add' X Y := by
    classical
    ext i j
    by_cases h : i = j
    · subst j; simp [channel, mul_add, Finset.sum_add_distrib]
    · simp [channel, h]
  map_smul' c X := by
    classical
    ext i j
    by_cases h : i = j
    · subst j; simp [channel, Finset.mul_sum, mul_left_comm]
    · simp [channel, h]

/-- Apply the channel to each system block while retaining the ancilla. -/
def amplify {n : ℕ} {A : Type*} (f : Bool)
    (X : Matrix (A × Bits n) (A × Bits n) ℂ) : Matrix (A × Bits n) (A × Bits n) ℂ :=
  Matrix.of fun p q => channel f (X.submatrix (Prod.mk p.1) (Prod.mk q.1)) p.2 q.2

def ancillaLift {n : ℕ} (A : Type*) [DecidableEq A] (K : Mat n) :
    Matrix (A × Bits n) (A × Bits n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then K p.2 q.2 else 0

lemma ancillaLift_sandwich {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (K : Mat n) (X : Matrix (A × Bits n) (A × Bits n) ℂ) (a c : A) (i j : Bits n) :
    (ancillaLift A K * X * (ancillaLift A K)ᴴ) (a,i) (c,j) =
    (K * X.submatrix (Prod.mk a) (Prod.mk c) * Kᴴ) i j := by
  classical
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
    ancillaLift, Finset.sum_mul, apply_ite (starRingEnd ℂ), mul_ite, ite_mul, Finset.sum_ite_irrel]

private lemma psd_sum {A I : Type*} [Fintype A] [Fintype I]
    (v : I → Matrix A A ℂ) (hv : ∀ i, (v i).PosSemidef) : (∑ i, v i).PosSemidef := by
  exact Finset.sum_induction v Matrix.PosSemidef (fun _ _ => Matrix.PosSemidef.add)
      Matrix.PosSemidef.zero (fun i _ => hv i)

/-- All finite-dimensional matrix amplifications preserve positivity. -/
theorem completely_positive {n : ℕ} {A : Type*} [Fintype A] (f : Bool)
    {X : Matrix (A × Bits n) (A × Bits n) ℂ} (hX : X.PosSemidef) :
    (amplify f X).PosSemidef := by
  classical
  have h : amplify f X = ∑ y : Bits n, ∑ b : Bits n,
      ancillaLift A (kraus f y b) * X * (ancillaLift A (kraus f y b))ᴴ := by
    ext ⟨a,i⟩ ⟨c,j⟩
    simp only [amplify, Matrix.of_apply, kraus_representation, Matrix.sum_apply, ancillaLift_sandwich]
  rw [h]
  exact psd_sum _ (fun y => psd_sum _ (fun b => hX.mul_mul_conjTranspose_same _))

def moment {n : ℕ} (X : Mat n) : ℂ := ∑ b, (parity b : ℂ) * X b b

private theorem difference_diag {n : ℕ} (X : Mat n) (y : Bits n) :
    channel false X y y - channel true X y y =
      (2/(2:ℂ)^n) * (parity y : ℂ) * moment X := by
  classical
  simp only [channel, Matrix.diagonal_apply_eq, ← Finset.sum_sub_distrib,
    moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [weight, bitSign, Bool.false_eq_true, if_false, if_true]
  push_cast
  ring

lemma different_iff_moment {n : ℕ} (X : Mat n) :
    channel false X ≠ channel true X ↔ moment X ≠ 0 := by
  classical
  constructor
  · intro hd hz
    apply hd
    ext y z
    by_cases h : y = z
    · subst z
      exact sub_eq_zero.mp (by rw [difference_diag, hz, mul_zero])
    · simp [channel, h]
  · intro hz he
    let y : Bits n := fun _ => false
    have hy : parity y = 1 := by simp [parity, y, bitSign]
    have v := difference_diag X y
    rw [he, sub_self, hy] at v
    simp at v
    exact hz v

private lemma local_moment (r : Local) :
    (∑ b : Bool, (bitSign b : ℂ) * localDensity r b b) ≠ 0 ↔ r.1 = 0 := by
  obtain ⟨i,s⟩ := r
  fin_cases i <;> cases s <;> norm_num [Fintype.sum_bool, bitSign, localDensity]

theorem different_on_probe {n : ℕ} (u : Probe n) :
    channel false (input u) ≠ channel true (input u) ↔ ∀ i, (u i).1 = 0 := by
  classical
  rw [different_iff_moment]
  have h : moment (input u) = ∏ i, ∑ b : Bool, (bitSign b : ℂ) * localDensity (u i) b b := by
    rw [Fintype.prod_sum]
    unfold moment
    apply Finset.sum_congr rfl
    intro b _
    simp [input, parity, Finset.prod_mul_distrib]
  rw [h]
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, local_moment]

private def zWords (n : ℕ) : Bits n ↪ Probe n where
  toFun b i := (0,b i)
  inj' := by
    intro b c h
    exact funext (fun i => congrArg Prod.snd (congrFun h i))

theorem channels_distinct (n : ℕ) : (channel (n:=n) false) ≠ channel true := by
  intro he
  let u : Probe n := fun _ => (0,true)
  exact (different_on_probe u).mpr (fun _ => rfl) (congrFun he (input u))

theorem detection_count (n : ℕ) :
    (univ.filter fun u : Probe n => channel false (input u) ≠ channel true (input u)).card =
      2^n := by
  classical
  have hs : (univ.filter fun u : Probe n => channel false (input u) ≠ channel true (input u)) =
      univ.map (zWords n) := by
    ext u
    simp only [mem_filter, mem_univ, true_and, different_on_probe, mem_map]
    constructor
    · intro h
      refine ⟨fun i => (u i).2, ?_⟩
      funext i
      exact Prod.ext (h i).symm rfl
    · rintro ⟨b,rfl⟩ i
      rfl
  simp [hs, Bits]

#print axioms kraus_representation
#print axioms kraus_normalized
#print axioms completely_positive
#print axioms trace_preserving
#print axioms unital
#print axioms channels_distinct
#print axioms detection_count
end
end ProductPauliWitness
