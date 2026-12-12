import ChannelLower
import ChannelWitness

/-! Sharp detection count for physical quantum channels on n qubits, with
complete positivity stated directly on all finite matrix amplifications. -/
namespace ProductPauliSharp
open ProductPauliDensity
open scoped ComplexOrder

abbrev Map (n : ℕ) := Mat n →ₗ[ℂ] Mat n

def amplify {n d : ℕ} (F : Map n) (X : Matrix (Fin d × Bits n) (Fin d × Bits n) ℂ) :
    Matrix (Fin d × Bits n) (Fin d × Bits n) ℂ :=
  Matrix.of fun p q => F (X.submatrix (Prod.mk p.1) (Prod.mk q.1)) p.2 q.2

/-- A complex-linear map preserving trace and positive semidefiniteness
after tensoring with every finite-dimensional identity channel. -/
def CPTP {n : ℕ} (F : Map n) : Prop :=
  (∀ X, (F X).trace = X.trace) ∧
    ∀ (d : ℕ) (X : Matrix (Fin d × Bits n) (Fin d × Bits n) ℂ),
      X.PosSemidef → (amplify F X).PosSemidef

theorem witness_CPTP {n : ℕ} (hn : 0 < n) (f : Bool) :
    CPTP (ProductPauliWitness.channelMap (n:=n) f) :=
  ⟨ProductPauliWitness.trace_preserving hn f,
   fun _ _ h => ProductPauliWitness.completely_positive f h⟩

def detectionCounts (n : ℕ) : Set ℕ := {k | ∃ F G : Map n,
  CPTP F ∧ CPTP G ∧ F ≠ G ∧
    k = PauliGrid.count (fun u : Probe n => F (input u) ≠ G (input u))}

theorem unrestricted_channel_minimum {n : ℕ} (hn : 0 < n) :
    IsLeast (detectionCounts n) (2^n) := by
  constructor
  · refine ⟨ProductPauliWitness.channelMap false, ProductPauliWitness.channelMap true,
      witness_CPTP hn false, witness_CPTP hn true, ?_, ?_⟩
    · intro h
      exact ProductPauliWitness.channels_distinct n (congrArg DFunLike.coe h)
    · classical
      rw [← ProductPauliWitness.detection_count n]
      apply congrArg Finset.card
      ext u
      simp [ProductPauliWitness.channelMap]
  · rintro _ ⟨F,G,_,_,hFG,rfl⟩
    exact distinct_maps_detected F G hFG

#print axioms unrestricted_channel_minimum
end ProductPauliSharp
