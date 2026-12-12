import PauliGrid
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace PauliIsometry
open Finset Matrix PauliGrid
open scoped BigOperators ComplexOrder
open ProductPauli (Bits)
variable {n : ℕ} {E : Type*} [Fintype E]

/-- The environment-indexed system matrices of a finite-dimensional dilation. -/
abbrev Family (E : Type*) (n : ℕ) := E → Matrix (Bits n) (Bits n) ℂ

/-- The dilation preserves the usual Hermitian inner product. -/
def Isometry (K : Family E n) : Prop :=
  ∀ a b : PauliGrid.Vector n, ∑ k, ip (K k *ᵥ a) (K k *ᵥ b) = ip a b

/-- The system output factors as the unchanged input times one environment vector. -/
def Sector (K : Family E n) (a : PauliGrid.Vector n) (u : E → ℂ) : Prop :=
  ∀ k i, (K k *ᵥ a) i = u k * a i

def Miss (K : Family E n) (x : Word n) : Prop := ∃ u, Sector K (probe x) u

/-- A dilation of the identity sends every input to itself with a fixed environment. -/
def ScalarFamily (K : Family E n) : Prop :=
  ∃ u : E → ℂ, ∀ k i j, K k i j = if i=j then u k else 0

theorem ip_self_eq_zero {ι : Type*} [Fintype ι] {v : ι → ℂ} :
    ip v v = 0 ↔ v = 0 := dotProduct_star_self_eq_zero

theorem ip_conj {ι : Type*} [Fintype ι] (a b : ι → ℂ) :
    (starRingEnd ℂ) (ip a b) = ip b a := by
  simp [ip, mul_comm]

private theorem ip_unit_pair_eq {ι : Type*} [Fintype ι] {u v : ι → ℂ}
    (hu : ip u u=1) (hv : ip v v=1) (huv : ip u v=1) : u=v := by
  have hvu : ip v u=1 := by rw [← ip_conj, huv, map_one]
  apply sub_eq_zero.mp
  apply ip_self_eq_zero.mp
  have : ip (u-v) (u-v) = ip u u - ip u v - ip v u + ip v v := by
    unfold ip
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply, map_sub]
    ring
  rw [this, hu,hv,huv,hvu]
  norm_num

private theorem ip_sector {K : Family E n} (hK : Isometry K)
    {a b : PauliGrid.Vector n} {u v : E → ℂ} (ha : Sector K a u) (hb : Sector K b v) :
    ip u v * ip a b = ip a b := by
  calc
    _ = ∑ k, ip (K k *ᵥ a) (K k *ᵥ b) := by
      unfold ip
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ha k i, hb k i, map_mul]
      ring
    _ = _ := hK a b
theorem sector_unique {K : Family E n} (hK : Isometry K)
    {x y : Word n} {u v : E → ℂ} (hx : Sector K (probe x) u) (hy : Sector K (probe y) v)
    (hxy : ip (probe x) (probe y) ≠ 0) : u=v := by
  have extract {a b : ℂ} (h : a*b=b) (hb : b≠0) : a=1 :=
    mul_right_cancel₀ hb (h.trans (one_mul b).symm)
  exact ip_unit_pair_eq (extract (ip_sector hK hx hx) (self_nonzero x))
    (extract (ip_sector hK hy hy) (self_nonzero y)) (extract (ip_sector hK hx hy) hxy)

theorem count_mono {α : Type*} [Fintype α] {p q : α → Prop}
    (h : ∀ i, p i → q i) : count p ≤ count q := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact h i hi

theorem count_one_sector {K : Family E n} (hK : ¬ScalarFamily K) {u : E → ℂ}
    (hu : ∀ x : Word n, Miss K x → Sector K (probe x) u) :
    5^n ≤ count (fun x : Word n => ¬Miss K x) := by
  classical
  have hentry : ∃ k i j, K k i j ≠ if i=j then u k else 0 := by
    by_contra! hh
    exact hK ⟨u,hh⟩
  obtain ⟨k,i,j,hj⟩ := hentry
  let f : ProductPauli.Coeff n := fun t => K k i t - if i=t then u k else 0
  have hf : f ≠ 0 := by
    intro heq
    apply hj
    apply sub_eq_zero.mp
    exact congrFun heq j
  refine (count_value_ge hf).trans (count_mono ?_)
  intro x hx hm
  apply hx
  have heq := hu x hm k i
  unfold value
  simp only [f, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul]
  simpa [Matrix.mulVec, dotProduct] using sub_eq_zero.mpr heq

/-- The (unnormalized) output density matrix on vector input a. -/
noncomputable def output (K : Family E n) (a : PauliGrid.Vector n) : Matrix (Bits n) (Bits n) ℂ :=
  fun i j => ∑ k, (K k *ᵥ a) i * (starRingEnd ℂ) ((K k *ᵥ a) j)

noncomputable def pureDensity (a : PauliGrid.Vector n) : Matrix (Bits n) (Bits n) ℂ :=
  fun i j => a i * (starRingEnd ℂ) (a j)


private theorem ip_scale {ι : Type*} [Fintype ι] (a b : ι → ℂ) (c d : ℂ) :
    ip (fun i => c*a i) (fun i => d*b i) = ((starRingEnd ℂ) c*d)*ip a b := by
  unfold ip
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  ring

private theorem ip_diff {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    ip (u-v) (u-v) = ip u u - ip u v - ip v u + ip v v := by
  unfold ip
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, map_sub]
  ring

theorem miss_iff_output {K : Family E n} (hK : Isometry K) (x : Word n) :
    Miss K x ↔ output K (probe x) = pureDensity (probe x) := by
  classical
  constructor
  · rintro ⟨u,hu⟩
    have h := ip_sector hK hu hu
    have h1 : ip u u = 1 := mul_right_cancel₀ (self_nonzero x) (h.trans (one_mul _).symm)
    ext i j
    change (∑ e, (K e *ᵥ probe x) i * (starRingEnd ℂ) ((K e *ᵥ probe x) j)) =
      probe x i * (starRingEnd ℂ) (probe x j)
    calc
      _ = (ip u u) * (probe x i * (starRingEnd ℂ) (probe x j)) := by
        unfold ip
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro e _
        rw [hu e i,hu e j,map_mul]
        ring
      _ = _ := by rw [h1,one_mul]
  · intro h
    let a := probe x
    let z : Bits n → E → ℂ := fun i e => (K e *ᵥ a) i
    have hGram (i j : Bits n) : ip (z i) (z j) = (starRingEnd ℂ) (a i)*a j := by
      simpa [ip, output, pureDensity, z, a, mul_comm] using congrFun (congrFun h j) i
    have ha : ∃ j, a j ≠ 0 := by
      by_contra! hz
      have hz' : a = 0 := funext hz
      have := self_nonzero x
      change ip a a ≠ 0 at this
      simp [hz',ip] at this
    obtain ⟨j,hj⟩ := ha
    refine ⟨fun e => z j e / a j, ?_⟩
    intro e i
    let u := fun k => a j * z i k
    let v := fun k => a i * z j k
    have he : u=v := by
      apply sub_eq_zero.mp
      apply ip_self_eq_zero.mp
      rw [ip_diff]
      simp only [u,v,ip_scale,hGram]
      ring
    change z i e = z j e / a j * a i
    field_simp
    linear_combination congrFun he e

#print axioms sector_unique
#print axioms miss_iff_output
end PauliIsometry
