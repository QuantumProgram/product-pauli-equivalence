import ChannelSharp
import UnitaryDetection
import Mathlib.Analysis.Matrix.Order

/-! Finite-dimensional Choi--Kraus equivalence for the definition of
complete positivity by matrix amplification used in this project. -/
namespace ProductPauliChoi
open Finset Matrix PauliComparison PauliIsometry
open ProductPauliDensity (Bits Probe input)
open ProductPauliSharp (Map CPTP amplify)
open scoped BigOperators ComplexOrder MatrixOrder

variable {n : ℕ} {E : Type*} [Fintype E]

noncomputable def krausMap (K : Family E n) : Map n where
  toFun := channel K
  map_add' _ _ := by simp [channel, Matrix.mul_add,Matrix.add_mul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [channel,Finset.smul_sum]

private theorem trace_identity (K : Family E n) (X : Mat n) :
    ((∑ k, (K k)ᴴ * K k) * X).trace = (channel K X).trace := by
  simp only [channel,Matrix.sum_mul,Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ => (Matrix.trace_mul_cycle (K k) X (K k)ᴴ).symm

theorem kraus_cptp (K : Family E n) (h : Complete K) : CPTP (krausMap K) := by
  constructor
  · intro X
    change (channel K X).trace = X.trace
    rw [← trace_identity,h,Matrix.one_mul]
  · intro d X hp
    let L := fun k => ProductPauliWitness.ancillaLift (Fin d) (K k)
    have he : amplify (krausMap K) X = ∑ k, L k * X * (L k)ᴴ := by
      ext ⟨a,i⟩ ⟨b,j⟩
      simp only [amplify,krausMap,LinearMap.coe_mk,AddHom.coe_mk,channel, Matrix.of_apply,
        Matrix.sum_apply,L,ProductPauliWitness.ancillaLift_sandwich]
    rw [he]
    exact Finset.sum_induction _ Matrix.PosSemidef (fun _ _ => Matrix.PosSemidef.add)
      Matrix.PosSemidef.zero (fun k _ => hp.mul_mul_conjTranspose_same (L k))

private theorem sandwich_single (K : Mat n) (i j a b : Bits n) :
    (K * (Matrix.single i j (1 : ℂ) : Mat n) * Kᴴ) a b = K a i * star (K b j) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · simp
  · intro t _ ht
    simp [Matrix.mul_single_apply_of_ne _ _ _ _ _ ht]
  · simp

private theorem agree_on_units {F G : Map n}
    (he : ∀ i j, F (Matrix.single i j 1) = G (Matrix.single i j 1)) : F = G := by
  apply LinearMap.ext
  intro X
  have hd : X = ∑ i, ∑ j, (X i j) • Matrix.single i j 1 := by
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single X
  rw [hd]
  simp only [map_sum,map_smul,he]

/-- Both the environment dimension and the Choi test dimension are explicit. -/
abbrev Environment (n : ℕ) := Fin (Fintype.card (Bits n)) × Bits n

theorem exists_complete_kraus {F : Map n} (hF : CPTP F) :
    ∃ K : Family (Environment n) n, Complete K ∧ F = krausMap K := by
  classical
  let e := Fintype.equivFin (Bits n)
  let z : Environment n → ℂ := fun p => if e p.2 = p.1 then 1 else 0
  let D := Matrix.vecMulVec z (star z)
  let C := amplify F D
  have hp : C.PosSemidef := hF.2 _ _ (Matrix.posSemidef_vecMulVec_self_star z)
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.nonneg
  let K : Family (Environment n) n := fun k a i => star (B k (e i,a))
  have hblock (i j : Bits n) :
      D.submatrix (Prod.mk (e i)) (Prod.mk (e j)) = Matrix.single i j 1 := by
    ext a b
    by_cases hi : a=i <;> by_cases hj : b=j <;>
      simp [D,z,Matrix.submatrix, Matrix.vecMulVec_apply,Matrix.single,hi,hj, Ne.symm, eq_comm]
  have he (i j : Bits n) : F (Matrix.single i j 1) = krausMap K (Matrix.single i j 1) := by
    ext a b
    have hh := congrFun (congrFun hB (e i,a)) (e j,b)
    change F (D.submatrix (Prod.mk (e i)) (Prod.mk (e j))) a b = (star B * B) (e i,a) (e j,b) at hh
    rw [hblock] at hh
    change F (Matrix.single i j 1) a b = channel K (Matrix.single i j 1) a b
    simp only [channel,Matrix.sum_apply,sandwich_single]
    simpa [K,Matrix.mul_apply,Matrix.star_eq_conjTranspose] using hh
  have hrep : F = krausMap K := agree_on_units he
  refine ⟨K,?_,hrep⟩
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro X
  rw [trace_identity,Matrix.one_mul]
  change ((krausMap K) X).trace = X.trace
  rw [← hrep]
  exact hF.1 X

theorem cptp_iff_kraus (F : Map n) :
    CPTP F ↔ ∃ K : Family (Environment n) n, Complete K ∧ F = krausMap K := by
  constructor
  · exact exists_complete_kraus
  · rintro ⟨K,h,rfl⟩
    exact kraus_cptp K h

theorem cptp_reference_lower (hn : 0<n) {F : Map n} {U : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hF : CPTP F)
    (hne : ∃ X, F X ≠ U * X * Uᴴ) :
    5^n-1 ≤ PauliGrid.count (fun u : Probe n => F (input u) ≠ U * input u * Uᴴ) := by
  obtain ⟨K,hK,rfl⟩ := exists_complete_kraus hF
  exact ProductPauliDetection.normalized_unitary_reference_lower hn hU hK hne

def referenceCounts (U : Mat n) : Set ℕ := {k | ∃ F : Map n, CPTP F ∧
    (∃ X, F X ≠ U * X * Uᴴ) ∧ k = PauliGrid.count (fun u : Probe n => F (input u) ≠ U * input u * Uᴴ)}

theorem unitary_reference_minimum (hn : 0<n) {U : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) : IsLeast (referenceCounts U) (5^n-1) := by
  constructor
  · obtain ⟨V,hV,hd,hc⟩ := ProductPauliDetection.normalized_sharp_for_every_unitary hn hU
    let K : Family Unit n := fun _ => V
    have hK : Complete K := by simpa [K,Complete] using Matrix.mem_unitaryGroup_iff'.mp hV
    refine ⟨krausMap K,kraus_cptp K hK,?_,?_⟩
    · simpa [K,krausMap,channel] using hd
    · simpa [K,krausMap,channel] using hc.symm
  · rintro k ⟨F,hF,hd,rfl⟩
    exact cptp_reference_lower hn hU hF hd

#print axioms cptp_iff_kraus
#print axioms cptp_reference_lower
#print axioms unitary_reference_minimum
end ProductPauliChoi
