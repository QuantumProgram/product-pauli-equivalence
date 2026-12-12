import PauliDetectionCore
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Coordinate Kraus actions and unitary changes of output basis. -/
namespace PauliComparison
open Finset Matrix PauliGrid PauliIsometry
open scoped BigOperators
open ProductPauli (Bits)
variable {n : ℕ} {E : Type*} [Fintype E]

abbrev Mat (n : ℕ) := Matrix (Bits n) (Bits n) ℂ

def Complete (K : Family E n) : Prop := ∑ k, (K k)ᴴ * K k = 1

noncomputable def channel (K : Family E n) (X : Mat n) : Mat n :=
  ∑ k, K k * X * (K k)ᴴ

noncomputable def align (U : Mat n) (K : Family E n) : Family E n := fun k => Uᴴ * K k

theorem isometry_of_complete {K : Family E n} (h : Complete K) : Isometry K := by
  intro a b
  change (∑ k, star (K k *ᵥ a) ⬝ᵥ (K k *ᵥ b)) = star a ⬝ᵥ b
  simp_rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  rw [← dotProduct_sum, ← Matrix.sum_mulVec,h,Matrix.one_mulVec]

theorem align_complete {U : Mat n} {K : Family E n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hK : Complete K) :
    Complete (align U K) := by
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  unfold Complete at *
  convert hK using 1
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (K k)ᴴ * (U * Uᴴ) * K k := by simp [align, Matrix.mul_assoc]
    _ = _ := by rw [hu,Matrix.mul_one]

theorem channel_pure (K : Family E n) (a : PauliGrid.Vector n) :
    channel K (pureDensity a) = output K a := by
  have hp : pureDensity a = Matrix.vecMulVec a (star a) := rfl
  ext i j
  simp only [channel,hp,Matrix.sum_apply,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec,Matrix.vecMulVec_apply]
  rfl

theorem align_channel (U : Mat n) (K : Family E n) (X : Mat n) :
    channel (align U K) X = Uᴴ * channel K X * U := by
  simp only [channel,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp [align,Matrix.mul_assoc]

private theorem scalar_channel {K : Family E n} (hK : Complete K) (hs : ScalarFamily K) :
    ∀ X, channel K X = X := by
  classical
  obtain ⟨u,hu⟩ := hs
  have hm (k : E) : K k = u k • (1 : Mat n) := by
    ext i j
    by_cases h : i=j <;> simp [hu,h]
  have h1 : ∑ k, (star (u k))*u k = 1 := by
    let b : Bits n := fun _ => false
    have he := congrFun (congrFun hK b) b
    simpa [hm,Matrix.sum_apply,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,mul_comm] using he
  intro X
  calc
    channel K X = ∑ k, (star (u k) * u k) • X := by
      apply Finset.sum_congr rfl
      intro k _
      simp [hm,Matrix.conjTranspose_smul,smul_smul,mul_comm]
    _ = X := by rw [← Finset.sum_smul,h1,one_smul]

theorem unitary_compare {U : Mat n} {K : Family E n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (X : Mat n) :
    channel (align U K) X = X ↔ channel K X = U * X * Uᴴ := by
  have hu : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hv : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [align_channel]
  constructor
  · intro h
    calc
      _ = (U * Uᴴ) * channel K X * (U * Uᴴ) := by rw [hu,Matrix.one_mul,Matrix.mul_one]
      _ = U * (Uᴴ * channel K X * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = _ := by rw [h]
  · intro h
    rw [h]
    calc
      _ = (Uᴴ * U) * X * (Uᴴ * U) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hv,Matrix.one_mul,Matrix.mul_one]

theorem nonscalar_of_different {U : Mat n} {K : Family E n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hK : Complete K)
    (hneq : ∃ X, channel K X ≠ U * X * Uᴴ) : ¬ScalarFamily (align U K) := by
  rintro hs
  obtain ⟨X,hX⟩ := hneq
  exact hX ((unitary_compare hU X).mp (scalar_channel (align_complete hU hK) hs X))

theorem comparison_count {U : Mat n} {K : Family E n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    count (fun x : Word n => output (align U K) (probe x) ≠ pureDensity (probe x)) =
      count (fun x : Word n =>
        channel K (pureDensity (probe x)) ≠ U * pureDensity (probe x) * Uᴴ) := by
  congr 1
  funext x
  apply propext
  rw [← channel_pure]
  exact not_congr (unitary_compare hU _)

#print axioms nonscalar_of_different
end PauliComparison
