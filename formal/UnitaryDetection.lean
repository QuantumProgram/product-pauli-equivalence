import CrossAgreement
import PauliComparison
import PauliReflection
import PauliNormalization

/-! Sharp exact detection counts for a unitary specification and a
trace-preserving Kraus implementation, including two unitary programs. -/
namespace ProductPauliDetection
open Finset Matrix PauliGrid PauliIsometry PauliComparison
open ProductPauli (Bits)
variable {n : ℕ} {E : Type*} [Fintype E]

theorem identity_lower (hn : 0<n) {K : Family E n} (hIso : Isometry K)
    (hdiff : ¬ScalarFamily K) :
    5^n-1 ≤ count (fun x : Word n => output K (probe x) ≠ pureDensity (probe x)) :=
  PauliDetection.detected_lower_of_cross n K hIso hdiff (ProductPauliCross.cross_bound n hn)

theorem reflection_exact (hn : 0<n) :
    count (fun x : Word n =>
      output (PauliReflection.reflect n) (probe x) ≠ pureDensity (probe x)) = 5^n-1 :=
  Nat.le_antisymm (PauliReflection.detected_upper n)
    (identity_lower hn (PauliReflection.isometry n) (PauliReflection.nonscalar hn))

/-- Unequal Kraus channels and unitary specifications are distinguished on
at least this many of the six-state product inputs. -/
theorem unitary_reference_lower (hn : 0<n) {U : Mat n} {K : Family E n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hK : Complete K)
    (hne : ∃ X, channel K X ≠ U * X * Uᴴ) :
    5^n-1 ≤ count (fun x : Word n =>
      channel K (pureDensity (probe x)) ≠ U * pureDensity (probe x) * Uᴴ) := by
  rw [← comparison_count hU]
  exact identity_lower hn (isometry_of_complete (align_complete hU hK))
    (nonscalar_of_different hU hK hne)

private theorem complete_single {V : Mat n} (hV : V ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    Complete (fun _ : Unit => V) := by
  simpa [Complete] using Matrix.mem_unitaryGroup_iff'.mp hV

theorem two_unitaries_lower (hn : 0<n) {U V : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (hne : ∃ X, V * X * Vᴴ ≠ U * X * Uᴴ) :
    5^n-1 ≤ count (fun x : Word n =>
      V * pureDensity (probe x) * Vᴴ ≠ U * pureDensity (probe x) * Uᴴ) := by
  simpa [channel] using unitary_reference_lower hn hU (complete_single hV) (by simpa [channel] using hne)

/-- The implementation obtained by composing the specification with the
marked phase reflection attains the lower bound, for every specification. -/
theorem sharp_for_every_unitary (hn : 0<n) {U : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    ∃ V ∈ Matrix.unitaryGroup (Bits n) ℂ,
      (∃ X, V * X * Vᴴ ≠ U * X * Uᴴ) ∧
      count (fun x : Word n =>
        V * pureDensity (probe x) * Vᴴ ≠ U * pureDensity (probe x) * Uᴴ) = 5^n-1 := by
  classical
  let V := U * PauliReflection.reflect n ()
  have hV : V ∈ Matrix.unitaryGroup (Bits n) ℂ :=
    (Matrix.unitaryGroup (Bits n) ℂ).mul_mem hU (PauliReflection.unitary n)
  have ha : align U (fun _ : Unit => V) = PauliReflection.reflect n := by
    funext k
    cases k
    change Uᴴ * (U * PauliReflection.reflect n ()) = _
    rw [← Matrix.mul_assoc, (show Uᴴ * U = 1 from Matrix.mem_unitaryGroup_iff'.mp hU),
      Matrix.one_mul]
  have hc := comparison_count (K := fun _ : Unit => V) hU
  rw [ha,reflection_exact hn] at hc
  have hcount : count (fun x : Word n =>
      V * pureDensity (probe x) * Vᴴ ≠ U * pureDensity (probe x) * Uᴴ) = 5^n-1 := by
    simpa [channel] using hc.symm
  refine ⟨V,hV,?_,hcount⟩
  by_contra! he
  have hz : (5:ℕ)^n ≤ 1 := by
    apply Nat.sub_eq_zero_iff_le.mp
    simpa [he,count] using hcount.symm
  exact (not_lt_of_ge hz) (one_lt_pow₀ (by decide) (by omega))

open ProductPauliDensity (Probe input)

/-- Comparison on the normalized projectors (I ± P)/2 on every wire. -/
theorem normalized_unitary_reference_lower (hn : 0<n) {U : Mat n} {K : Family E n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hK : Complete K)
    (hne : ∃ X, channel K X ≠ U * X * Uᴴ) :
    5^n-1 ≤ count (fun x : Probe n => channel K (input x) ≠ U * input x * Uᴴ) := by
  rw [PauliNormalization.count_normalized]
  exact unitary_reference_lower hn hU hK hne

/-- Distinct unitary matrices modulo a common scalar give inequivalent
programs. The tested inputs are trace-one density operators. -/
theorem normalized_unitaries_mod_phase (hn : 0<n) {U V : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (hdiff : ¬∃ z : ℂ, V = z • U) :
    5^n-1 ≤ count (fun x : Probe n => V * input x * Vᴴ ≠ U * input x * Uᴴ) := by
  classical
  let K : Family Unit n := fun _ => V
  have hs : ¬ScalarFamily (align U K) := by
    rintro ⟨u,hu⟩
    have hr : Uᴴ * V = u () • (1 : Mat n) := by
      ext i j
      have h := hu () i j
      by_cases he : i=j <;> simpa [align,K,he] using h
    apply hdiff
    refine ⟨u (),?_⟩
    calc
      V = (U * Uᴴ) * V := by rw [(show U * Uᴴ = 1 from Matrix.mem_unitaryGroup_iff.mp hU), Matrix.one_mul]
      _ = U * (u () • (1 : Mat n)) := by rw [Matrix.mul_assoc,hr]
      _ = _ := by rw [Matrix.mul_smul,Matrix.mul_one]
  have hl := identity_lower hn (isometry_of_complete (align_complete hU (complete_single hV))) hs
  rw [comparison_count hU, ← PauliNormalization.count_normalized] at hl
  simpa [K,channel] using hl

theorem normalized_sharp_for_every_unitary (hn : 0<n) {U : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    ∃ V ∈ Matrix.unitaryGroup (Bits n) ℂ, (∃ X, V * X * Vᴴ ≠ U * X * Uᴴ) ∧
      count (fun x : Probe n => V * input x * Vᴴ ≠ U * input x * Uᴴ) = 5^n-1 := by
  obtain ⟨V,hV,hd,hc⟩ := sharp_for_every_unitary hn hU
  refine ⟨V,hV,hd,?_⟩
  have h := PauliNormalization.count_normalized U (fun _ : Unit => V)
  simpa [channel] using h.trans (by simpa [channel] using hc)

#print axioms normalized_unitary_reference_lower
#print axioms normalized_unitaries_mod_phase
#print axioms normalized_sharp_for_every_unitary
#print axioms unitary_reference_lower
#print axioms two_unitaries_lower
#print axioms sharp_for_every_unitary
end ProductPauliDetection
