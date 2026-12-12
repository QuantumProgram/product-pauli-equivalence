import ProductDensity
import PauliGrid
/-! The tensor code bound on the actual complex matrix entries of normalized product
inputs. Its last theorem applies to all complex-linear matrix maps, including the
linear extensions of finite-dimensional quantum channels. -/
namespace ProductPauliDensity
open scoped BigOperators
open Finset
noncomputable section

private def test (M : Bool → Bool → ℂ) (r : Local) : ℂ :=
  ∑ i, ∑ j, M i j * localDensity r i j

private lemma pair_sum (M : Bool → Bool → ℂ) (i : Fin 3) :
    test M (i,true) + test M (i,false) = M false false + M true true := by
  fin_cases i <;> norm_num [test, localDensity, Fintype.sum_bool] <;> ring

private lemma all_zero {M : Bool → Bool → ℂ} (h : ∀ r, test M r = 0) : M = 0 := by
  have h00 := h (0,true)
  have h11 := h (0,false)
  have hx := h (1,true)
  have hy := h (2,true)
  norm_num [test, localDensity, Fintype.sum_bool] at h00 h11 hx hy
  rw [h00, h11] at hx hy
  have eq1 : M true false + M false true = 0 := by linear_combination 2*hx
  have eq2 : (M true false - M false true) * Complex.I = 0 := by linear_combination 2*hy
  have eq3 := (mul_eq_zero.mp eq2).resolve_right Complex.I_ne_zero
  funext i j
  cases i <;> cases j
  · exact h00
  · change _ = (0:ℂ); linear_combination (eq1-eq3)/2
  · change _ = (0:ℂ); linear_combination (eq1+eq3)/2
  · exact h11

private lemma test_two {M : Bool → Bool → ℂ} (hM : M ≠ 0) :
    ∃ r s, r ≠ s ∧ test M r ≠ 0 ∧ test M s ≠ 0 := by
  classical
  obtain ⟨r,hr⟩ : ∃ r, test M r ≠ 0 := by
    by_contra! hh; exact hM (all_zero hh)
  by_contra! atMost
  have hz (s : Local) (hs : r ≠ s) : test M s = 0 := atMost r s hs hr
  obtain ⟨i,b⟩ := r
  let j : Fin 3 := if i = 0 then 1 else 0
  have ij : i ≠ j := by dsimp [j]; split <;> simp_all
  have hsum := pair_sum M j
  rw [hz _ (fun e => ij (congrArg Prod.fst e)), hz _ (fun e => ij (congrArg Prod.fst e))] at hsum
  have eqi := pair_sum M i
  rw [← hsum, add_zero] at eqi
  cases b
  · rw [hz (i,true) (by simp), zero_add] at eqi; exact hr eqi
  · rw [hz (i,false) (by simp), add_zero] at eqi; exact hr eqi

def eval {n : ℕ} (A : Mat n) (u : Probe n) : ℂ := ∑ i, ∑ j, A i j * input u i j

private def reduced {n : ℕ} (A : Mat (n+1)) (r : Local) : Mat n := Matrix.of fun i j =>
  test (fun a b => A (Fin.cons a i) (Fin.cons b j)) r

private lemma eval_cons {n : ℕ} (A : Mat (n+1)) (r : Local) (u : Probe n) :
    eval A (Fin.cons r u) = eval (reduced A r) u := by
  classical
  unfold eval
  rw [PauliGrid.sum_cons]
  have inner (x : Bits (n+1)) := PauliGrid.sum_cons (fun j : Bits (n+1) => A x j * input (Fin.cons r u) x j)
  simp_rw [inner]
  simp only [input, Matrix.of_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  unfold reduced test
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ a : Bool, ∑ j : Bits n, ∑ b : Bool, _ := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

theorem matrix_support {n : ℕ} {A : Mat n} (ha : A ≠ 0) :
    2^n ≤ PauliGrid.count (fun u : Probe n => eval A u ≠ 0) := by
  classical
  induction n with
  | zero =>
    let b : Bits 0 := default
    have h : A b b ≠ 0 := by
      intro hh
      exact ha (Matrix.ext fun i j => by simpa only [Subsingleton.elim i b, Subsingleton.elim j b] using hh)
    have he (i j : Bits 0) : A i j ≠ 0 := by
      rw [Subsingleton.elim i b, Subsingleton.elim j b]
      exact h
    have hv (u : Probe 0) : eval A u ≠ 0 := by
      simp only [eval, input, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty, mul_one, Fintype.sum_unique]
      exact he _ _
    simp [PauliGrid.count,hv,Probe]
  | succ n ih =>
    obtain ⟨x,y,hxy⟩ : ∃ x y, A x y ≠ 0 := by
      by_contra! h; exact ha (Matrix.ext h)
    let M := fun a b => A (Fin.cons a (Fin.tail x)) (Fin.cons b (Fin.tail y))
    have hm : M ≠ 0 := by
      intro he; exact hxy (by simpa [M,Fin.cons_self_tail] using congrFun (congrFun he (x 0)) (y 0))
    obtain ⟨r,s,hrs,hr,hs⟩ := test_two hm
    have good (t : Local) (ht : test M t ≠ 0) : reduced A t ≠ 0 := fun he =>
      ht (congrFun (congrFun he (Fin.tail x)) (Fin.tail y))
    let c := fun t => PauliGrid.count (fun u : Probe n => eval (reduced A t) u ≠ 0)
    have countEq : PauliGrid.count (fun u : Probe (n+1) => eval A u ≠ 0) = ∑ t, c t := by
      rw [PauliGrid.count_eq_sum, PauliGrid.sum_cons]
      simp_rw [eval_cons, ← PauliGrid.count_eq_sum]
      rfl
    rw [countEq,pow_succ]
    have hb : c r+c s ≤ ∑ t, c t := by
      calc
        _ = ∑ t ∈ ({r,s} : Finset Local), c t := by simp [hrs]
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg (fun t => Nat.zero_le _)
    have h1 := ih (good r hr)
    have h2 := ih (good s hs)
    change 2^n ≤ c r at h1
    change 2^n ≤ c s at h2
    omega

private def unitEntry {α : Type*} [DecidableEq α] (i j : α) : Matrix α α ℂ :=
  Matrix.of fun a b => if i=a ∧ j=b then 1 else 0

private theorem expand_matrix {α : Type*} [Fintype α] [DecidableEq α] (X : Matrix α α ℂ) :
    ∑ i, ∑ j, X i j • unitEntry i j = X := by
  ext a b
  simp [unitEntry, Matrix.sum_apply, ite_and, mul_ite]

/-- The output matrix type can have a different dimension from the input.
The proof needs only the linearity shared by all quantum channels. -/
theorem distinct_maps_detected {n : ℕ} {β : Type*} (F G : Mat n →ₗ[ℂ] Matrix β β ℂ)
    (h : F ≠ G) :
    2^n ≤ PauliGrid.count (fun u : Probe n => F (input u) ≠ G (input u)) := by
  classical
  let D := F-G
  obtain ⟨X,i,j,hij⟩ : ∃ X i j, D X i j ≠ 0 := by
    by_contra! hz
    exact h (LinearMap.ext fun X => Matrix.ext fun i j => sub_eq_zero.mp (hz X i j))
  let A : Mat n := Matrix.of fun a b => D (unitEntry a b) i j
  have hev (Y : Mat n) :
      D Y i j = ∑ a, ∑ b, A a b * Y a b := by
    conv_lhs => rw [← expand_matrix Y]
    simp [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, A, mul_comm]
  have hn : A ≠ 0 := by
    intro eq; apply hij; simp [hev, eq]
  refine (matrix_support hn).trans (Finset.card_le_card ?_)
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ,true_and] at hu ⊢
  intro he
  apply hu
  change (∑ a, ∑ b, A a b * input u a b) = 0
  rw [← hev]
  change F (input u) i j - G (input u) i j = 0
  rw [he, sub_self]

#print axioms distinct_maps_detected
end
end ProductPauliDensity
