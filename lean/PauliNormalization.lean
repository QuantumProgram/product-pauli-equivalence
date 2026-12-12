import PauliComparison
import ProductDensity

/-! The normalized density operators used in both models are the projectors
onto the same six product rays, under an explicit relabeling. -/
namespace PauliNormalization
open Finset Matrix PauliGrid PauliIsometry PauliComparison
open scoped BigOperators
open ProductPauliDensity (Local Probe input localDensity)
variable {n : ℕ} {E : Type*} [Fintype E]

def localEquiv : Fin 6 ≃ Local where
  toFun r := ![(0,false),(0,true),(1,true),(1,false),(2,true),(2,false)] r
  invFun r := match r.1.1 with
    | 0 => if r.2 then 1 else 0
    | 1 => if r.2 then 2 else 3
    | _ => if r.2 then 4 else 5
  left_inv r := by fin_cases r <;> rfl
  right_inv := by rintro ⟨a,b⟩; fin_cases a <;> cases b <;> rfl

def labels (n : ℕ) : Word n ≃ Probe n :=
  Equiv.piCongrRight fun _ => localEquiv

private theorem local_scaled (r : Fin 6) (i j : Bool) :
    localDensity (localEquiv r) i j =
      (ip (site r) (site r))⁻¹ * (site r i * (starRingEnd ℂ) (site r j)) := by
  fin_cases r <;> cases i <;> cases j <;>
    norm_num [localEquiv,localDensity,site,ip,Fintype.sum_bool,Complex.I_mul_I] <;> ring

theorem normalized_input (x : Word n) : input (labels n x) =
    (ip (probe x) (probe x))⁻¹ • pureDensity (probe x) := by
  ext i j
  change (∏ k, localDensity (localEquiv (x k)) (i k) (j k)) =
    (ip (probe x) (probe x))⁻¹ * (probe x i * (starRingEnd ℂ) (probe x j))
  simp_rw [local_scaled]
  simp [probe_ip,probe, Finset.prod_mul_distrib]

theorem trace_one (x : Probe n) : (input x).trace = 1 := by
  obtain ⟨w,rfl⟩ := (labels n).surjective x
  have ht : (pureDensity (probe w)).trace = ip (probe w) (probe w) := by
    unfold Matrix.trace
    simp [Matrix.diag,pureDensity,ip,mul_comm]
  rw [normalized_input,Matrix.trace_smul,ht]
  simp [self_nonzero]

theorem projector (x : Probe n) : input x * (input x)ᴴ = input x := by
  classical
  obtain ⟨w,rfl⟩ := (labels n).surjective x
  let v := probe w
  have hp : pureDensity v = Matrix.vecMulVec v (star v) := rfl
  have hh : (pureDensity v)ᴴ = pureDensity v := by
    ext i j
    simp [Matrix.conjTranspose_apply,pureDensity,mul_comm]
  have hi : star (ip v v) = ip v v := ip_conj v v
  have hd : (pureDensity v) * pureDensity v = (ip v v) • pureDensity v := by
    rw [hp,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul]
    rfl
  rw [normalized_input]
  change ((ip v v)⁻¹ • pureDensity v) * ((ip v v)⁻¹ • pureDensity v)ᴴ = _
  rw [Matrix.conjTranspose_smul,hh, star_inv₀,hi,Matrix.smul_mul,Matrix.mul_smul,hd]
  simp only [smul_smul, inv_mul_cancel₀ (show ip v v ≠ 0 from self_nonzero w), mul_one]
  rfl

open scoped ComplexOrder in
theorem positive (x : Probe n) : (input x).PosSemidef := by
  rw [← projector x]
  exact Matrix.posSemidef_self_mul_conjTranspose (input x)

private theorem scale_conjugation (U : Mat n) (c : ℂ) (X : Mat n) :
    U * (c • X) * Uᴴ = c • (U * X * Uᴴ) := by
  rw [Matrix.mul_smul, Matrix.smul_mul]

private theorem scale_channel (K : Family E n) (c : ℂ) (X : Mat n) :
    channel K (c • X) = c • channel K X := by
  simp only [channel,Matrix.mul_smul, Matrix.smul_mul,Finset.smul_sum]

theorem count_normalized (U : Mat n) (K : Family E n) :
    count (fun x : Probe n => channel K (input x) ≠ U * input x * Uᴴ) =
      count (fun x : Word n =>
        channel K (pureDensity (probe x)) ≠ U * pureDensity (probe x) * Uᴴ) := by
  classical
  rw [count_eq_sum,count_eq_sum, ← (labels n).sum_comp]
  apply Finset.sum_congr rfl
  intro w _
  rw [normalized_input,scale_channel,scale_conjugation]
  simp [smul_right_inj (inv_ne_zero (self_nonzero w))]

#print axioms normalized_input
#print axioms count_normalized
end PauliNormalization
