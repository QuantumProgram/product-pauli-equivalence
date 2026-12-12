import PauliSupport
import Mathlib.Tactic

/-! Coordinates of actual tensor-product Pauli vectors, their inner products,
and the support of ordinary complex linear functionals on the grid. -/
namespace PauliGrid
open Finset
open scoped BigOperators
open ProductPauli

abbrev Word (n : ℕ) := Fin n → Fin 6
abbrev Vector (n : ℕ) := Bits n → ℂ

def site (r : Fin 6) (b : Bool) : ℂ :=
  if b then ![1, 0, 1, -1, Complex.I, -Complex.I] r
  else ![0, 1, 1, 1, 1, 1] r

def mate : Fin 6 → Fin 6 := ![1,0,3,2,5,4]

@[simp] theorem mate_mate (r : Fin 6) : mate (mate r) = r := by
  fin_cases r <;> rfl

theorem ne_mate (r : Fin 6) : r ≠ mate r := by fin_cases r <;> decide

def probe {n : ℕ} (x : Word n) : Vector n := fun b => ∏ i, site (x i) (b i)

noncomputable def ip {ι : Type*} [Fintype ι] (x y : ι → ℂ) : ℂ :=
  ∑ i, (starRingEnd ℂ) (x i) * y i

private theorem site_zero (r s : Fin 6) : ip (site r) (site s) = 0 ↔ r = mate s := by
  fin_cases r <;> fin_cases s <;>
    norm_num [ip, Fintype.sum_bool, site, mate, Complex.ext_iff, Complex.I_mul_I] <;> decide

theorem probe_ip {n : ℕ} (x y : Word n) :
    ip (probe x) (probe y) = ∏ i, ip (site (x i)) (site (y i)) := by
  classical
  unfold ip probe
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_prod, Finset.prod_mul_distrib]

theorem orthogonal_iff {n : ℕ} (x y : Word n) :
    ip (probe x) (probe y) = 0 ↔ ∃ i, x i = mate (y i) := by
  classical
  simp [probe_ip, Finset.prod_eq_zero_iff, site_zero]

theorem self_nonzero {n : ℕ} (x : Word n) : ip (probe x) (probe x) ≠ 0 :=
  fun h => by obtain ⟨i,hi⟩ := (orthogonal_iff x x).mp h; exact ne_mate _ hi

noncomputable def value {n : ℕ} (f : Coeff n) (x : Word n) : ℂ :=
  ∑ b, f b * probe x b

theorem sum_cons {M α : Type*} [Fintype α] [AddCommMonoid M] {n : ℕ}
    (g : (Fin (n+1) → α) → M) :
    ∑ x, g x = ∑ h : α, ∑ t : Fin n → α, g (Fin.cons h t) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => α)).sum_comp g, Fintype.sum_prod_type]
  rfl

private theorem site_eval (a b : ℂ) (r : Fin 6) :
    a * site r false + b * site r true = evaluateRay a b (finSuccEquiv 5 r) := by
  fin_cases r
  · change a * 0 + b * 1 = b
    ring
  · change a * 1 + b * 0 = a + 0*b
    ring
  · change a * 1 + b * 1 = a + 1*b
    ring
  · change a * 1 + b * (-1) = a + (-1)*b
    ring
  · change a * 1 + b * Complex.I = a + Complex.I*b
    ring
  · change a * 1 + b * (-Complex.I) = a + (-Complex.I)*b
    ring

private theorem value_cons {n : ℕ} (f : Coeff (n+1)) (r : Fin 6) (x : Word n) :
    value f (Fin.cons r x) = value (slice f (finSuccEquiv 5 r)) x := by
  classical
  unfold value
  rw [sum_cons, Fintype.sum_bool, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  simp only [probe, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, ProductPauli.slice]
  rw [← site_eval]
  ring

noncomputable def count {α : Type*} [Fintype α] (p : α → Prop) : ℕ := by
  classical exact (univ.filter p).card

theorem count_eq_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    count p = ∑ a, if p a then 1 else 0 := by
  classical
  unfold count
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : p a <;> simp [h]

theorem count_support (n : ℕ) (f : Coeff n) :
    count (fun x : Word n => value f x ≠ 0) = supportCount n f := by
  classical
  induction n with
  | zero =>
    by_cases h : f = 0
    · simp [h, count, value, supportCount]
    · have hu : f (fun i => Fin.elim0 i) ≠ 0 := by
        intro hf
        apply h
        funext i
        simpa [Subsingleton.elim i (fun j => Fin.elim0 j)] using hf
      have ha (w : Word 0) : value f w ≠ 0 := by
        simpa [value, probe, Fintype.sum_unique, Subsingleton.elim (default : Bits 0) (fun i => Fin.elim0 i)] using hu
      simp [count, supportCount, ha, h, Word]
  | succ n ih =>
    rw [count_eq_sum, sum_cons]
    simp_rw [value_cons]
    simp_rw [← count_eq_sum, ih]
    exact (finSuccEquiv 5).sum_comp (fun r => supportCount n (slice f r))

theorem count_value_ge {n : ℕ} {f : Coeff n} (hf : f ≠ 0) :
    5^n ≤ count (fun x : Word n => value f x ≠ 0) := by
  rw [count_support]
  exact support_lower_bound n f hf

#print axioms orthogonal_iff
#print axioms count_value_ge
end PauliGrid
