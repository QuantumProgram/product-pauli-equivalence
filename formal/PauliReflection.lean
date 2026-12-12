import PauliIsometry
import Mathlib.LinearAlgebra.UnitaryGroup

/-! The phase reflection at the all-zero computational basis state.
The filtration in the upper bound counts actual output density matrices. -/
namespace PauliReflection
open Finset Matrix PauliGrid PauliIsometry
open ProductPauli (Bits)
open scoped BigOperators
variable {n : ℕ}

def marked (n : ℕ) : Bits n := fun _ => false

def phase (b : Bits n) : ℂ := if b = marked n then -1 else 1

def reflect (n : ℕ) : Family Unit n := fun _ => Matrix.diagonal phase

theorem action (x : PauliGrid.Vector n) (b : Bits n) :
    (reflect n () *ᵥ x) b = phase b * x b := by
  classical
  simp [reflect, Matrix.mulVec, dotProduct, Matrix.diagonal, ite_mul]

theorem isometry (n : ℕ) : Isometry (reflect n) := by
  intro a b
  simp only [Fintype.sum_unique]
  unfold ip
  apply Finset.sum_congr rfl
  intro j _
  change (starRingEnd ℂ) ((reflect n () *ᵥ a) j) * ((reflect n () *ᵥ b) j) = _
  rw [action,action]
  by_cases h : j=marked n <;> simp [phase,h]

theorem unitary (n : ℕ) : reflect n () ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change Matrix.diagonal phase * (Matrix.diagonal phase)ᴴ = (1 : Matrix (Bits n) (Bits n) ℂ)
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext b
  by_cases h : b=marked n <;> simp [phase,h]

theorem nonscalar (hn : 0 < n) : ¬ScalarFamily (reflect n) := by
  rintro ⟨u,hu⟩
  let b : Bits n := fun _ => true
  have hb : b ≠ marked n := by
    intro h
    exact Bool.noConfusion (congrFun h ⟨0, hn⟩)
  have hz := hu () (marked n) (marked n)
  have ho := hu () b b
  simp [reflect,phase] at hz
  simp [reflect,phase,hb] at ho
  norm_num [← ho] at hz

private theorem miss_zero_label {x : Word n} (i : Fin n) (h : x i = 0) :
    Miss (reflect n) x := by
  have hz : probe x (marked n)=0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [marked,h,site]
  refine ⟨fun _ => 1, ?_⟩
  intro e b
  cases e
  rw [action]
  by_cases hb : b=marked n <;> simp [phase,hb,hz]

private theorem miss_ones (n : ℕ) : Miss (reflect n) (fun _ => 1 : Word n) := by
  classical
  refine ⟨fun _ => -1, ?_⟩
  intro e b
  cases e
  rw [action]
  by_cases hb : b=marked n
  · simp [phase,hb]
  · have hi : ∃ i, b i = true := by
      by_contra! h
      apply hb
      funext i
      simpa [marked] using h i
    obtain ⟨i,hi⟩ := hi
    have hz : probe (fun _ => 1 : Word n) b = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi,site]
    simp [hz]

private def liftWord (w : Fin n → Fin 5) : Word n := fun i => (w i).succ

private theorem lift_injective (n : ℕ) : Function.Injective (@liftWord n) := by
  intro x y h
  funext i
  exact Fin.succ_inj.mp (congrFun h i)

theorem detected_upper (n : ℕ) :
    count (fun x : Word n => output (reflect n) (probe x) ≠ pureDensity (probe x)) ≤ 5^n-1 := by
  classical
  let T := (univ : Finset (Fin n → Fin 5)).image liftWord
  let w : Word n := fun _ => 1
  have hw : w ∈ T := by
    apply Finset.mem_image.mpr
    exact ⟨fun _ => 0, Finset.mem_univ _, rfl⟩
  have hcard : (T.erase w).card=5^n-1 := by
    rw [Finset.card_erase_of_mem hw, Finset.card_image_of_injective _ (lift_injective n)]
    simp
  rw [← hcard]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ,true_and] at hx
  have hd := hx
  have hm : ¬Miss (reflect n) x := fun h => hd ((miss_iff_output (isometry n) x).mp h)
  have hn (i : Fin n) : x i ≠ 0 := fun hi => hm (miss_zero_label i hi)
  refine Finset.mem_erase.mpr ⟨fun he => hm (he ▸ miss_ones n), Finset.mem_image.mpr ?_⟩
  refine ⟨fun i => (x i).pred (hn i), Finset.mem_univ _, ?_⟩
  funext i
  exact Fin.succ_pred (x i) (hn i)

#print axioms detected_upper
end PauliReflection
