import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! Cross-agreeing families of six-letter words. The numerical induction is
split according to whether some first-letter fiber exceeds the preceding bound.
A cyclic shift of the six letters pairs different indices in the small-fiber case. -/

namespace ProductPauliCross
open Finset
open scoped BigOperators

abbrev Letter := Fin 6
abbrev Word (n : ℕ) := Fin n → Letter

def Cross {n : ℕ} (A B : Finset (Word n)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ∃ i, x i = y i

theorem Cross.symm {n : ℕ} {A B : Finset (Word n)} (h : Cross A B) : Cross B A := by
  intro y hy x hx
  obtain ⟨i, hi⟩ := h x hx y hy
  exact ⟨i, hi.symm⟩

private def fiber {n : ℕ} (A : Finset (Word (n+1))) (i : Letter) : Finset (Word n) :=
  univ.filter fun w => Fin.cons i w ∈ A

private lemma sum_fiber {n : ℕ} (A : Finset (Word (n+1))) :
    (∑ i, (fiber A i).card) = A.card := by
  classical
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Letter)
  let f : Word (n+1) → ℕ := fun w => if w ∈ A then 1 else 0
  calc
    (∑ i, (fiber A i).card) = ∑ ij : Letter × Word n, f (e ij) := by
      simp only [Fintype.sum_prod_type, fiber, f, e, Fin.consEquiv, Finset.card_filter]
      rfl
    _ = ∑ w, f w := e.sum_comp f
    _ = A.card := by simp [f]

private lemma fiber_cap {n : ℕ} (A : Finset (Word (n+1))) (i : Letter) :
    (fiber A i).card ≤ 6^n := by
  simpa [Word, Letter] using Finset.card_le_univ (fiber A i)

private lemma fiber_cross {n : ℕ} {A B : Finset (Word (n+1))} (h : Cross A B)
    {i j : Letter} (hij : i ≠ j) : Cross (fiber A i) (fiber B j) := by
  intro x hx y hy
  obtain ⟨k, hk⟩ := h (Fin.cons i x) (Finset.mem_filter.mp hx).2
    (Fin.cons j y) (Finset.mem_filter.mp hy).2
  refine Fin.cases ?_ (fun l hl => ?_) k hk
  · intro hzero
    exact (hij hzero).elim
  · exact ⟨l, hl⟩

private lemma word_one {A B : Finset (Word 1)} (hB : B.Nonempty) (h : Cross A B) :
    A.card ≤ 1 := by
  classical
  obtain ⟨y, hy⟩ := hB
  have eqY : ∀ x ∈ A, x = y := by
    intro x hx
    obtain ⟨i, hi⟩ := h x hx y hy
    exact funext (fun j => (Subsingleton.elim j i) ▸ hi)
  exact Finset.card_le_one.mpr (fun x hx z hz => (eqY x hx).trans (eqY z hz).symm)

private lemma small_sum (a b : Letter → ℕ) (K : ℕ) (ha : ∀ i, a i ≤ K)
    (hb : ∀ j, b j ≤ K)
    (hoff : ∀ i j, i ≠ j → 0 < a i → 0 < b j → a i + b j ≤ K) :
    (∑ i, a i) + (∑ j, b j) ≤ 6*K := by
  have hp (i j : Letter) (hne : i ≠ j) : a i + b j ≤ K := by
    by_cases hz : a i = 0
    · simpa [hz] using hb j
    by_cases hy : b j = 0
    · simpa [hy] using ha i
    exact hoff i j hne (Nat.pos_of_ne_zero hz) (Nat.pos_of_ne_zero hy)
  have p0 := hp 0 1 (by decide)
  have p1 := hp 1 2 (by decide)
  have p2 := hp 2 3 (by decide)
  have p3 := hp 3 4 (by decide)
  have p4 := hp 4 5 (by decide)
  have p5 := hp 5 0 (by decide)
  simp [Fin.sum_univ_succ]
  omega

/-- If a first fiber exceeds K, all opposite mass is in that same letter.
The alternative records whether the opposite fiber also exceeds K. -/
private lemma large_sum (a b : Letter → ℕ) (N K : ℕ)
    (ha : ∀ i, a i ≤ N) (hb : ∀ j, b j ≤ N) (hpos : 0 < ∑ j, b j)
    (hoff : ∀ i j, i ≠ j → 0 < a i → 0 < b j → a i + b j ≤ K)
    (i : Letter) (hi : K < a i) :
    ((∑ j, a j) + (∑ j, b j) ≤ 2*N) ∨
    ((∑ j, a j) + (∑ j, b j) + 4*(∑ j, b j) ≤ N+5*K) := by
  classical
  have bz (j : Letter) (hj : j ≠ i) : b j = 0 := by
    by_contra! hn
    have h := hoff i j (Ne.symm hj) (by omega) (by omega)
    omega
  have bs : (∑ j, b j) = b i :=
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => bz j hj)
  rw [bs] at hpos ⊢
  by_cases hbi : K < b i
  · left
    have az (j : Letter) (hj : j ≠ i) : a j = 0 := by
      by_contra! hn
      have h := hoff j i hj (by omega) hpos
      omega
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj => az j hj)]
    have := ha i
    have := hb i
    omega
  · right
    have hjs (j : Letter) (hj : j ≠ i) : a j ≤ K - b i := by
      by_cases hz : a j = 0
      · simp [hz]
      · have := hoff j i hj (Nat.pos_of_ne_zero hz) hpos
        omega
    have hcap : (∑ j ∈ (univ.erase i), a j) ≤ 5 * (K-b i) := by
      calc
        _ ≤ ∑ _j ∈ (univ.erase i), (K-b i) :=
          Finset.sum_le_sum fun j hj => hjs j (Finset.mem_erase.mp hj).1
        _ = _ := by simp
    have heq := Finset.sum_erase_add univ a (Finset.mem_univ i)
    have := ha i
    omega

private lemma two_fibers_fit (m : ℕ) : 5*5^(m+1) ≤ 4*6^(m+1)+1 := by
  induction m with
  | zero => decide
  | succ n ih =>
    have hp : 0 < 6^(n+1) := by positivity
    rw [pow_succ 5 (n+1), pow_succ 6 (n+1)]
    omega

/-- A two-sided nonempty cross-agreeing pair in the six-letter product.
The additive formula is equivalent to the upper bound 6^n - 5^n + 1. -/
private theorem cross_estimate (n : ℕ) (hn : 0 < n) (A B : Finset (Word n))
    (hA : A.Nonempty) (hB : B.Nonempty) (h : Cross A B) :
    A.card + B.card + 5^n ≤ 6^n+1 ∧
      (3 ≤ n → A.card + B.card + 5^n = 6^n+1 → A.card = 1 ∨ B.card = 1) := by
  classical
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h1 := word_one hB h
      have h2 := word_one hA h.symm
      norm_num
      omega
    | succ l =>
      let N := 6^(l+1)
      let D := 5^(l+1)
      let K := N-D+1
      let a : Letter → ℕ := fun j => (fiber A j).card
      let b : Letter → ℕ := fun j => (fiber B j).card
      have ha (i : Letter) : a i ≤ N := fiber_cap A i
      have hb (i : Letter) : b i ≤ N := fiber_cap B i
      have sa : (∑ i, a i) = A.card := sum_fiber A
      have sb : (∑ i, b i) = B.card := sum_fiber B
      have hpa : 0 < ∑ i, a i := sa ▸ Finset.card_pos.mpr hA
      have hpb : 0 < ∑ i, b i := sb ▸ Finset.card_pos.mpr hB
      have hd : D ≤ N := Nat.pow_le_pow_left (by decide) _
      have hd5 : 5 ≤ D := by
        dsimp [D]
        rw [pow_succ]
        have t : 0 < 5^l := by positivity
        omega
      have hK : K+D=N+1 := by dsimp [K]; omega
      have h2 : 5*D ≤ 4*N+1 := two_fibers_fit l
      have hgap (ht : 3 ≤ l+2) : 5 < D ∧ 5*D < 4*N+1 := by
        cases l with
        | zero => omega
        | succ k =>
          change 5 < 5^(k+1+1) ∧ 5*5^(k+1+1) < 4*6^(k+1+1)+1
          have hprev := two_fibers_fit k
          have p5 : 1 < 5^(k+1) := one_lt_pow₀ (by decide) (by omega)
          have p6 : 1 < 6^(k+1) := one_lt_pow₀ (by decide) (by omega)
          rw [pow_succ 5 (k+1), pow_succ 6 (k+1)]
          omega
      have hoff (i j : Letter) (hne : i ≠ j) (h1 : 0 < a i) (h2' : 0 < b j) :
          a i + b j ≤ K := by
        have t := (ih (by omega) (fiber A i) (fiber B j) (Finset.card_pos.mp h1)
          (Finset.card_pos.mp h2') (fiber_cross h hne)).1
        change a i + b j + D ≤ N+1 at t
        omega
      rw [pow_succ 5 (l+1), pow_succ 6 (l+1)]
      change A.card + B.card + D*5 ≤ N*6+1 ∧
        (3 ≤ l+2 → A.card + B.card + D*5 = N*6+1 → A.card = 1 ∨ B.card = 1)
      by_cases hsmallA : ∀ i, a i ≤ K
      · by_cases hsmallB : ∀ j, b j ≤ K
        · have t := small_sum a b K hsmallA hsmallB hoff
          constructor
          · omega
          · intro hn3 he
            have := hgap hn3
            omega
        · push_neg at hsmallB
          obtain ⟨j,hj⟩ := hsmallB
          have t := large_sum b a N K hb ha hpa
            (fun x y hxy hxp hyp => by simpa [Nat.add_comm] using hoff y x hxy.symm hyp hxp) j hj
          constructor
          · rcases t with t|t <;> omega
          · intro hn3 he
            have := hgap hn3
            rcases t with t|t <;> omega
      · push_neg at hsmallA
        obtain ⟨i,hi⟩ := hsmallA
        have t := large_sum a b N K ha hb hpb hoff i hi
        constructor
        · rcases t with t|t <;> omega
        · intro hn3 he
          have := hgap hn3
          rcases t with t|t <;> omega

theorem cross_bound (n : ℕ) (hn : 0 < n) (A B : Finset (Word n))
    (hA : A.Nonempty) (hB : B.Nonempty) (h : Cross A B) :
    A.card + B.card + 5^n ≤ 6^n+1 :=
  (cross_estimate n hn A B hA hB h).1

theorem cross_equality_singleton (n : ℕ) (hn : 3 ≤ n) (A B : Finset (Word n))
    (hA : A.Nonempty) (hB : B.Nonempty) (h : Cross A B)
    (he : A.card + B.card + 5^n = 6^n+1) : A.card = 1 ∨ B.card = 1 :=
  (cross_estimate n (by omega) A B hA hB h).2 hn he

/-- All words agreeing with the center in at least one position. -/
def neighborhood {n : ℕ} (w : Word n) : Finset (Word n) :=
  (Fintype.piFinset fun i => univ.erase (w i))ᶜ

@[simp] theorem mem_neighborhood {n : ℕ} (x w : Word n) :
    x ∈ neighborhood w ↔ ∃ i, x i = w i := by
  classical
  simp [neighborhood, Fintype.mem_piFinset]

theorem neighborhood_card {n : ℕ} (w : Word n) :
    (neighborhood w).card + 5^n = 6^n := by
  classical
  have h := Finset.card_compl_add_card (Fintype.piFinset fun i => univ.erase (w i))
  simpa [neighborhood, Word, Letter] using h

theorem singleton_neighborhood_cross {n : ℕ} (w : Word n) : Cross {w} (neighborhood w) := by
  intro x hx y hy
  obtain rfl := Finset.mem_singleton.mp hx
  obtain ⟨i, hi⟩ := (mem_neighborhood y x).mp hy
  exact ⟨i,hi.symm⟩

private theorem equality_of_singleton {n : ℕ} {A B : Finset (Word n)} (h : Cross A B)
    (he : A.card + B.card + 5^n = 6^n+1) (ha : A.card = 1) :
    ∃ w, A = {w} ∧ B = neighborhood w := by
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp ha
  refine ⟨w,rfl, Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨i, hi⟩ := h w (by simp) y hy
    exact (mem_neighborhood y w).mpr ⟨i,hi.symm⟩
  · have hc := neighborhood_card w
    simp only [Finset.card_singleton] at he
    omega

/-- In dimensions at least three, precisely the singleton-neighborhood pairs attain equality. -/
theorem cross_equality_iff (n : ℕ) (hn : 3 ≤ n) (A B : Finset (Word n))
    (hA : A.Nonempty) (hB : B.Nonempty) (h : Cross A B) :
    A.card + B.card + 5^n = 6^n+1 ↔
    (∃ w, A = {w} ∧ B = neighborhood w) ∨ (∃ w, B = {w} ∧ A = neighborhood w) := by
  constructor
  · intro he
    rcases cross_equality_singleton n hn A B hA hB h he with ha|hb
    · exact Or.inl (equality_of_singleton h he ha)
    · exact Or.inr (equality_of_singleton h.symm (by omega) hb)
  · rintro (⟨w,rfl,rfl⟩|⟨w,rfl,rfl⟩) <;> have hcard := neighborhood_card w <;>
      simp only [Finset.card_singleton] <;> omega

#print axioms cross_bound
#print axioms cross_equality_singleton
#print axioms cross_equality_iff
end ProductPauliCross
