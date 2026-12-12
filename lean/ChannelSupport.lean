import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Support of a real linear functional evaluated on product Pauli density
operators. The Pauli-basis coefficient for I is indexed by none, and the other
three coefficients by some axis. The two density inputs for each axis are
(I + P)/2 and (I - P)/2. -/

namespace ProductPauliChannel

open scoped BigOperators
abbrev BasisLabel := Option (Fin 3)
abbrev LocalInput := Fin 3 × Bool
abbrev Words (n : ℕ) := Fin n → BasisLabel
abbrev Coeff (n : ℕ) := Words n → ℝ

noncomputable def value (a b : ℝ) (sign : Bool) : ℝ :=
  if sign then (a + b)/2 else (a - b)/2

noncomputable def slice {n : ℕ} (f : Coeff (n+1)) (r : LocalInput) : Coeff n := fun w =>
  value (f (Fin.cons none w)) (f (Fin.cons (some r.1) w)) r.2

private theorem one_sign {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ∃ sign, value a b sign ≠ 0 := by
  by_contra! h
  have h1 := h true
  have h2 := h false
  simp [value] at h1 h2
  exact ha (by linarith)

private theorem two_live {n : ℕ} {f : Coeff (n+1)} (hf : f ≠ 0) :
    ∃ r s : LocalInput, r ≠ s ∧ slice f r ≠ 0 ∧ slice f s ≠ 0 := by
  classical
  obtain ⟨u, hu⟩ : ∃ u, f u ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  let w := Fin.tail u
  by_cases ha : f (Fin.cons none w) = 0
  · have he : f (Fin.cons (u 0) w) ≠ 0 := by simpa [w, Fin.cons_self_tail] using hu
    cases ha0 : u 0 with
    | none => rw [ha0] at he; exact (he ha).elim
    | some j =>
      rw [ha0] at he
      refine ⟨(j, true), (j, false), by simp, ?_, ?_⟩
      · intro hx
        have h := congrFun hx w
        exact he (by simpa [slice, value, ha] using h)
      · intro hx
        have h := congrFun hx w
        exact he (by simpa [slice, value, ha] using h)
  · obtain ⟨s, hs⟩ := one_sign ha (f (Fin.cons (some (0 : Fin 3)) w))
    obtain ⟨t, ht⟩ := one_sign ha (f (Fin.cons (some (1 : Fin 3)) w))
    exact ⟨(0,s), (1,t), by simp, fun he => hs (congrFun he w), fun he => ht (congrFun he w)⟩

noncomputable def supportCount : (n : ℕ) → Coeff n → ℕ
  | 0, f => by classical exact if f = 0 then 0 else 1
  | n+1, f => ∑ r : LocalInput, supportCount n (slice f r)

theorem support_lower_bound : ∀ (n : ℕ) (f : Coeff n), f ≠ 0 → 2^n ≤ supportCount n f := by
  classical
  intro n
  induction n with
  | zero => intro f hf; simp [supportCount, hf]
  | succ n ih =>
    intro f hf
    obtain ⟨r,s,hrs,hr,hs⟩ := two_live hf
    calc
      2^(n+1) = 2^n + 2^n := by rw [pow_succ]; omega
      _ ≤ supportCount n (slice f r) + supportCount n (slice f s) :=
        Nat.add_le_add (ih _ hr) (ih _ hs)
      _ = ∑ t ∈ ({r, s} : Finset LocalInput), supportCount n (slice f t) := by simp [hrs]
      _ ≤ supportCount (n+1) f := by
        change _ ≤ ∑ t : LocalInput, supportCount n (slice f t)
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- Coefficient array supported on one Pauli-basis tensor, with scalar value c. -/
noncomputable def pauliWord (n : ℕ) (c : ℝ) : Coeff n := fun w =>
  if ∀ j, w j = some 0 then c else 0

private theorem slice_pauliWord (n : ℕ) (c : ℝ) (r : LocalInput) :
    slice (pauliWord (n+1) c) r =
      if r.1 = 0 then pauliWord n (if r.2 then c/2 else -c/2) else 0 := by
  classical
  obtain ⟨j, b⟩ := r
  funext w
  cases b <;> by_cases hj : j = 0 <;> by_cases hw : ∀ t, w t = some 0 <;>
    simp [slice, value, pauliWord, Fin.forall_fin_succ, hj, hw]

@[simp] private theorem slice_zero {n : ℕ} (r : LocalInput) : slice (0 : Coeff (n+1)) r = 0 := by
  funext w
  cases r.2 <;> simp_all [slice, value]

@[simp] theorem support_zero (n : ℕ) : supportCount n 0 = 0 := by
  induction n with
  | zero => simp [supportCount]
  | succ n ih => simp [supportCount, ih]

theorem pauliWord_nonzero (n : ℕ) {c : ℝ} (hc : c ≠ 0) : pauliWord n c ≠ 0 := by
  intro h
  have eq := congrFun h (fun _ => some 0)
  exact hc (by simpa [pauliWord] using eq)

theorem support_bound_attained (n : ℕ) {c : ℝ} (hc : c ≠ 0) :
    supportCount n (pauliWord n c) = 2^n := by
  classical
  induction n generalizing c with
  | zero => simp [supportCount, pauliWord_nonzero 0 hc]
  | succ n ih =>
    have hpos : c/2 ≠ 0 := div_ne_zero hc (by norm_num)
    have hneg : -c/2 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) (by norm_num)
    simp [supportCount, Fintype.sum_prod_type, Fin.sum_univ_three,
      slice_pauliWord, ih hpos, ih hneg, pow_succ, Nat.mul_comm, two_mul]

#print axioms support_lower_bound
#print axioms support_bound_attained

end ProductPauliChannel
