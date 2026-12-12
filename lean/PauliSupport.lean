import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Support of a complex multilinear coefficient tensor on the product Pauli grid.
The vector representatives are (0,1) and (1,s) for s = 0, 1, -1, i, -i. -/

namespace ProductPauli

open Finset
open scoped BigOperators
abbrev Ray := Option (Fin 5)
abbrev Bits (n : ℕ) := Fin n → Bool
abbrev Coeff (n : ℕ) := Bits n → ℂ

def slope : Fin 5 → ℂ := ![0, 1, -1, Complex.I, -Complex.I]

private theorem slope_injective : Function.Injective slope := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | exfalso; norm_num [slope, Complex.ext_iff] at h

def evaluateRay (a b : ℂ) : Ray → ℂ
  | none => b
  | some s => a + slope s * b

theorem two_zeros (a b : ℂ) {r s : Ray} (hrs : r ≠ s)
    (hr : evaluateRay a b r = 0) (hs : evaluateRay a b s = 0) : a = 0 ∧ b = 0 := by
  cases r with
  | none =>
    cases s with
    | none => exact (hrs rfl).elim
    | some j =>
      change b = 0 at hr
      change a + slope j * b = 0 at hs
      exact ⟨by simpa [hr] using hs, hr⟩
  | some i =>
    cases s with
    | none =>
      change b = 0 at hs
      change a + slope i * b = 0 at hr
      exact ⟨by simpa [hs] using hr, hs⟩
    | some j =>
      change a + slope i * b = 0 at hr
      change a + slope j * b = 0 at hs
      have hd : slope i - slope j ≠ 0 := sub_ne_zero.mpr (fun h => hrs (congrArg some (slope_injective h)))
      have hp : (slope i - slope j) * b = 0 := by linear_combination hr - hs
      have hb := (mul_eq_zero.mp hp).resolve_left hd
      exact ⟨by simpa [hb] using hr, hb⟩

/-- Contraction on the first qubit, using computational-basis coefficients. -/
def slice {n : ℕ} (f : Coeff (n+1)) (r : Ray) : Coeff n := fun w =>
  evaluateRay (f (Fin.cons false w)) (f (Fin.cons true w)) r

private theorem common_zero {n : ℕ} {f : Coeff (n+1)} {r s : Ray} (hrs : r ≠ s)
    (hr : slice f r = 0) (hs : slice f s = 0) : f = 0 := by
  funext u
  have h := two_zeros _ _ hrs (congrFun hr (Fin.tail u)) (congrFun hs (Fin.tail u))
  change f u = 0
  rw [← Fin.cons_self_tail u]
  cases hbit : u 0 with
  | false => exact h.1
  | true => exact h.2

/-- Count nonzero amplitudes at all sampled product rays, recursively in the
number of qubits. At zero qubits the coefficient array has one entry. -/
noncomputable def supportCount : (n : ℕ) → Coeff n → ℕ
  | 0, f => by classical exact if f = 0 then 0 else 1
  | n+1, f => ∑ r : Ray, supportCount n (slice f r)

theorem support_lower_bound : ∀ (n : ℕ) (f : Coeff n), f ≠ 0 → 5^n ≤ supportCount n f := by
  classical
  intro n
  induction n with
  | zero =>
    intro f hf
    simp [supportCount, hf]
  | succ n ih =>
    intro f hf
    have hgood : ∃ bad : Ray, ∀ r, r ≠ bad → slice f r ≠ 0 := by
      by_cases hzero : ∃ r, slice f r = 0
      · obtain ⟨bad, hb⟩ := hzero
        exact ⟨bad, fun r hr hz => hf (common_zero hr hz hb)⟩
      · exact ⟨none, fun r _ h => hzero ⟨r, h⟩⟩
    obtain ⟨bad, h⟩ := hgood
    have card : (Finset.univ.erase bad).card = 5 := by simp
    calc
      5^(n+1) = ∑ _r ∈ Finset.univ.erase bad, 5^n := by simp [card, pow_succ, Nat.mul_comm]
      _ ≤ ∑ r ∈ Finset.univ.erase bad, supportCount n (slice f r) :=
        Finset.sum_le_sum fun r hr => ih _ (h r (Finset.mem_erase.mp hr).1)
      _ ≤ supportCount (n+1) f := by
        change _ ≤ ∑ r : Ray, supportCount n (slice f r)
        exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

/-- A tensor attaining the lower bound has exactly one identically zero
first-site contraction. Without such a contraction all six branches would
contribute at least the lower bound for one fewer qubit. -/
theorem extremizer_has_one_zero_slice {n : ℕ} {f : Coeff (n+1)} (hf : f ≠ 0)
    (hcount : supportCount (n+1) f = 5^(n+1)) : ∃! r : Ray, slice f r = 0 := by
  classical
  have hex : ∃ r : Ray, slice f r = 0 := by
    by_contra! hn
    have hsum : (∑ _r : Ray, 5^n) ≤ supportCount (n+1) f :=
      Finset.sum_le_sum fun r _ => support_lower_bound n _ (hn r)
    have heq : (∑ _r : Ray, 5^n) = 6 * 5^n := by simp
    rw [heq, hcount, pow_succ] at hsum
    have hp : 0 < 5^n := by positivity
    omega
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, hr, fun s hs => by
    by_contra hne
    exact hf (common_zero hne hs hr)⟩

@[simp] private theorem slice_zero {n : ℕ} (r : Ray) : slice (0 : Coeff (n+1)) r = 0 := by
  funext w
  cases r <;> simp [slice, evaluateRay]

@[simp] theorem support_zero (n : ℕ) : supportCount n 0 = 0 := by
  induction n with
  | zero => simp [supportCount]
  | succ n ih => simp [supportCount, ih]

/-- Computational-basis tensor with its only nonzero entry at the all-zero word. -/
def markedCoeff : (n : ℕ) → Coeff n
  | 0 => fun _ => 1
  | n+1 => fun w => if w 0 then 0 else markedCoeff n (Fin.tail w)

@[simp] private theorem marked_slice_none (n : ℕ) : slice (markedCoeff (n+1)) none = 0 := by
  funext w
  simp [slice, markedCoeff, evaluateRay]

@[simp] private theorem marked_slice_some (n : ℕ) (s : Fin 5) :
    slice (markedCoeff (n+1)) (some s) = markedCoeff n := by
  funext w
  simp [slice, markedCoeff, evaluateRay]

theorem marked_nonzero (n : ℕ) : markedCoeff n ≠ 0 := by
  have h : markedCoeff n (fun _ => false) = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  intro hz
  simp [hz] at h

theorem support_bound_attained (n : ℕ) : supportCount n (markedCoeff n) = 5^n := by
  classical
  induction n with
  | zero => simp [supportCount, marked_nonzero]
  | succ n ih => simp [supportCount, Fintype.sum_option, ih, pow_succ, Nat.mul_comm]

/-- All product words with nonzero overlap with the all-zero computational
state. The map inserts a finite slope in every coordinate. -/
def liftWord {n : ℕ} (w : Fin n → Fin 5) : Fin n → Ray := fun j => some (w j)

private theorem liftWord_injective {n : ℕ} : Function.Injective (@liftWord n) :=
  fun _ _ h => funext (fun j => Option.some.inj (congrFun h j))

noncomputable def candidateWords (n : ℕ) : Finset (Fin n → Ray) := by
  classical exact Finset.univ.image liftWord

theorem candidate_iff (n : ℕ) (u : Fin n → Ray) :
    u ∈ candidateWords n ↔ ∀ j, u j ≠ none := by
  classical
  constructor
  · intro h
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
    exact fun j => by simp [liftWord]
  · intro h
    exact Finset.mem_image.mpr ⟨fun j => (u j).get (Option.isSome_iff_ne_none.mpr (h j)),
      Finset.mem_univ _, funext fun j => Option.some_get _⟩

/-- Remove the one parallel input. The remaining words have no orthogonal
local factor and at least one local ray distinct from the mark. -/
noncomputable def reflectionDetections (n : ℕ) : Finset (Fin n → Ray) := by
  classical exact (candidateWords n).erase (liftWord fun _ => 0)

theorem reflection_count (n : ℕ) : (reflectionDetections n).card = 5^n - 1 := by
  classical
  have member : liftWord (fun _ : Fin n => (0 : Fin 5)) ∈ candidateWords n :=
    Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
  rw [reflectionDetections, Finset.card_erase_of_mem member]
  simp [candidateWords, Finset.card_image_of_injective _ liftWord_injective]

#print axioms two_zeros
#print axioms support_lower_bound
#print axioms extremizer_has_one_zero_slice
#print axioms support_bound_attained
#print axioms candidate_iff
#print axioms reflection_count

end ProductPauli
