import PauliGrid
import PauliNormalization
import UnitaryDetection
import ChoiKraus
import Mathlib

/-! Finite adversarial games for choosing a marked ray or a measured Pauli axis
word. Double counting identifies a witness against every probe distribution. -/
namespace PauliMinimax
open Finset
open scoped BigOperators
noncomputable section

def mass {I J : Type*} [Fintype I] (win : I → J → Prop) (p : I → ℝ) (j : J) : ℝ := by
  classical exact ∑ i, if win i j then p i else 0

/-- If every input hits exactly k witnesses, some witness receives at most its
uniform incidence probability under every normalized input distribution. -/
theorem averaging {I J : Type*} [Fintype I] [Fintype J] [Nonempty J]
    (win : I → J → Prop) (k : ℕ)
    (hcard : ∀ i, PauliGrid.count (win i) = k) (p : I → ℝ) (hp : ∑ i, p i = 1) :
    ∃ j, mass win p j ≤ (k : ℝ) / Fintype.card J := by
  classical
  have hsum : ∑ j, mass win p j = (k:ℝ) := by
    unfold mass
    rw [Finset.sum_comm]
    have h i : (∑ j, if win i j then p i else 0) = (k:ℝ) * p i := by
      rw [← Finset.sum_filter]
      simp [← hcard i, PauliGrid.count]
    simp only [h, ← Finset.mul_sum, hp, mul_one]
  have h : ∑ j, mass win p j ≤ ∑ _j : J, (k:ℝ) / Fintype.card J := by
    rw [hsum]
    have hpos : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm, div_mul_cancel₀ _ hpos]
  obtain ⟨j,_,hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
  exact ⟨j,hj⟩

/-- Detection by the phase reflection marked at w. -/
def markedWin {n : ℕ} (x w : PauliGrid.Word n) : Prop :=
  x ≠ w ∧ ∀ i, w i ≠ PauliGrid.mate (x i)

theorem marked_degree {n : ℕ} (x : PauliGrid.Word n) :
    PauliGrid.count (markedWin x) = 5^n-1 := by
  classical
  let t := Fintype.piFinset fun i => univ.erase (PauliGrid.mate (x i))
  have hx : x ∈ t := by simpa [t,Fintype.mem_piFinset] using fun i => PauliGrid.ne_mate (x i)
  have hs : (univ.filter (markedWin x)) = t.erase x := by
    ext w
    simp [t,markedWin,Fintype.mem_piFinset,ne_comm]
  rw [PauliGrid.count, hs, Finset.card_erase_of_mem hx]
  simp [t]

theorem marked_game_upper {n : ℕ} (p : PauliGrid.Word n → ℝ) (hp : ∑ x, p x = 1) :
    ∃ w, mass markedWin p w ≤ ((5^n-1 : ℕ) : ℝ) / 6^n := by
  simpa [PauliGrid.Word] using averaging markedWin _ marked_degree p hp

/-- Detection by a parity-channel pair measured along the given local axes. -/
def axisWin {n : ℕ} (x : ProductPauliDensity.Probe n) (a : Fin n → Fin 3) : Prop :=
  a = fun i => (x i).1

theorem axis_game_upper {n : ℕ} (p : ProductPauliDensity.Probe n → ℝ) (hp : ∑ x, p x = 1) :
    ∃ a, mass axisWin p a ≤ 1 / (3:ℝ)^n := by
  have hd (x : ProductPauliDensity.Probe n) : PauliGrid.count (axisWin x) = 1 := by
    classical
    unfold PauliGrid.count
    refine Finset.card_eq_one.mpr ⟨fun i => (x i).1, ?_⟩
    ext a
    simp [axisWin]
  simpa using averaging axisWin 1 hd p hp

/-- Worst-case probabilities guaranteed by a choice of input distribution. -/
def guarantees {I J : Type*} [Fintype I] (win : I → J → Prop) : Set ℝ :=
  {r | ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, r ≤ mass win p j}

def uniform (I : Type*) [Fintype I] : I → ℝ := fun _ => 1 / Fintype.card I

lemma uniform_sum (I : Type*) [Fintype I] [Nonempty I] : ∑ i, uniform I i = 1 := by
  have hn : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, hn]

lemma uniform_mass {I J : Type*} [Fintype I] (win : I → J → Prop) (j : J) :
    mass win (uniform I) j = (PauliGrid.count (fun i => win i j) : ℝ) / Fintype.card I := by
  classical
  unfold mass PauliGrid.count
  rw [← Finset.sum_filter]
  simp [uniform,div_eq_mul_inv]

private lemma marked_symmetric {n : ℕ} (x w : PauliGrid.Word n) : markedWin x w ↔ markedWin w x := by
  have flip {r s : Fin 6} (h : r ≠ PauliGrid.mate s) : s ≠ PauliGrid.mate r := by
    intro he
    exact h (by simp [he])
  constructor <;> rintro ⟨h,hh⟩ <;> exact ⟨h.symm, fun i => flip (hh i)⟩

theorem marked_minimax (n : ℕ) :
    IsGreatest (guarantees (@markedWin n)) (((5^n-1 : ℕ) : ℝ) / 6^n) := by
  constructor
  · refine ⟨uniform _, fun x => by simp [uniform], uniform_sum _, ?_⟩
    intro w
    rw [uniform_mass]
    have he : (fun x => markedWin x w) = markedWin w := funext fun x => propext (marked_symmetric x w)
    simp [he,marked_degree,PauliGrid.Word]
  · rintro r ⟨p,_,hp,hv⟩
    obtain ⟨w, hw⟩ := marked_game_upper p hp
    exact (hv w).trans hw

private def axisWords {n : ℕ} (a : Fin n → Fin 3) :
    ProductPauliDensity.Bits n ↪ ProductPauliDensity.Probe n where
  toFun b i := (a i,b i)
  inj' := fun _ _ h => funext fun i => congrArg Prod.snd (congrFun h i)

theorem axis_degree {n : ℕ} (a : Fin n → Fin 3) :
    PauliGrid.count (fun x => axisWin x a) = 2^n := by
  classical
  unfold PauliGrid.count
  have he : (univ.filter fun x => axisWin x a) = univ.map (axisWords a) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,axisWin,mem_map]
    constructor
    · intro h
      refine ⟨fun i => (x i).2, ?_⟩
      funext i
      exact Prod.ext (congrFun h i) rfl
    · rintro ⟨b,rfl⟩
      rfl
  simp [he,ProductPauliDensity.Bits]

theorem axis_minimax (n : ℕ) :
    IsGreatest (guarantees (@axisWin n)) (1 / (3:ℝ)^n) := by
  constructor
  · refine ⟨uniform _, fun x => by simp [uniform], uniform_sum _, ?_⟩
    intro a
    rw [uniform_mass,axis_degree]
    simp only [ProductPauliDensity.Probe,ProductPauliDensity.Local,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_prod,Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul]
    rw [mul_pow]
    field_simp
    norm_num
  · rintro r ⟨p,_,hp,hv⟩
    obtain ⟨a, ha⟩ := axis_game_upper p hp
    exact (hv a).trans ha

section Reflections
open PauliGrid PauliNormalization PauliIsometry ProductPauliDensity Matrix
open scoped Matrix ComplexOrder

def ray {n : ℕ} (w : Word n) : Mat n := input (labels n w)
def reflection {n : ℕ} (w : Word n) : Mat n := 1 - ray w - ray w

private theorem ray_hermitian {n : ℕ} (w : Word n) : (ray w)ᴴ = ray w :=
  (positive (labels n w)).isHermitian.eq

private theorem ray_idempotent {n : ℕ} (w : Word n) : ray w * ray w = ray w := by
  have h : ray w * (ray w)ᴴ = ray w := projector (labels n w)
  rwa [ray_hermitian] at h

private theorem ray_nonzero {n : ℕ} (w : Word n) : ray w ≠ 0 := by
  intro h
  have ht : (ray w).trace = 1 := trace_one (labels n w)
  simp [h] at ht

private theorem ray_orth {n : ℕ} {u w : Word n} (h : ip (probe u) (probe w) = 0) :
    ray u * ray w = 0 := by
  have hp (x : Vector n) : pureDensity x = Matrix.vecMulVec x (star x) := rfl
  have h' : star (probe u) ⬝ᵥ probe w = 0 := h
  simp [ray, normalized_input, hp,
    Matrix.vecMulVec_mul_vecMulVec, h']

private theorem reflection_hermitian {n : ℕ} (w : Word n) :
    (reflection w)ᴴ = reflection w := by
  simp [reflection,ray_hermitian]

theorem reflection_unitary {n : ℕ} (w : Word n) :
    reflection w ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change reflection w * (reflection w)ᴴ = 1
  rw [reflection_hermitian]
  simp [reflection, sub_mul, mul_sub, ray_idempotent]

private theorem reflection_scalar_obstruction {n : ℕ} (hn : 0 < n) (w : Word n) :
    ¬∃ z : ℂ, reflection w = z • (1 : Mat n) := by
  rintro ⟨z,hz⟩
  let t : Word n := fun i => mate (w i)
  have hot : ip (probe w) (probe t) = 0 := (orthogonal_iff w t).mpr ⟨⟨0,hn⟩, by simp [t]⟩
  have minus : reflection w * ray w = (-1 : ℂ) • ray w := by
    simp [reflection,sub_mul,ray_idempotent]
  have plus : reflection w * ray t = (1 : ℂ) • ray t := by
    simp [reflection,sub_mul,ray_orth hot]
  rw [hz,Matrix.smul_mul, Matrix.one_mul] at minus plus
  have h1 : z = -1 := smul_left_injective ℂ (ray_nonzero w) minus
  have h2 : z = 1 := smul_left_injective ℂ (ray_nonzero t) plus
  norm_num [h2] at h1

private theorem reflection_detection {n : ℕ} (w x : Word n)
    (h : reflection w * ray x * (reflection w)ᴴ ≠ ray x) : markedWin x w := by
  constructor
  · rintro rfl
    apply h
    rw [reflection_hermitian]
    simp [reflection,sub_mul,mul_sub,ray_idempotent]
  · intro i he
    apply h
    have ho : ip (probe w) (probe x) = 0 := (orthogonal_iff w x).mpr ⟨i,he⟩
    have ho' : ip (probe x) (probe w) = 0 := by rw [← ip_conj, ho, map_zero]
    rw [reflection_hermitian]
    simp [reflection,sub_mul,mul_sub,ray_orth ho,ray_orth ho']

theorem mass_mono {I J : Type*} [Fintype I] (v w : I → J → Prop) (p : I → ℝ) (j : J)
    (hp : ∀ i, 0 ≤ p i) (h : ∀ i, v i j → w i j) : mass v p j ≤ mass w p j := by
  classical
  unfold mass
  apply Finset.sum_le_sum
  intro i _
  by_cases hv : v i j
  · simp [hv,h i hv]
  · by_cases hw : w i j <;> simp [hv,hw,hp]

/-- For every input distribution an actual non-scalar unitary reflection
against the identity attains at most the uniform worst-case probability. -/
theorem physical_unitary_upper {n : ℕ} (hn : 0 < n) (p : Word n → ℝ)
    (hpos : ∀ x, 0 ≤ p x) (hp : ∑ x, p x = 1) :
    ∃ U ∈ Matrix.unitaryGroup (Bits n) ℂ, (¬∃ z : ℂ, U = z • (1 : Mat n)) ∧
      (∑ x : Word n, if U * ray x * Uᴴ ≠ ray x then p x else 0) ≤
        ((5^n-1 : ℕ) : ℝ) / 6^n := by
  classical
  obtain ⟨w, hw⟩ := marked_game_upper p hp
  refine ⟨reflection w,reflection_unitary w,reflection_scalar_obstruction hn w,?_⟩
  refine le_trans ?_ hw
  apply Finset.sum_le_sum
  intro x _
  by_cases hd : reflection w * ray x * (reflection w)ᴴ ≠ ray x
  · simp [hd,reflection_detection w x hd]
  · by_cases hh : markedWin x w <;> simp [hd,hh,hpos]
end Reflections

section AxisChannels
open ProductPauliDensity ProductPauliSharp Matrix
open scoped Matrix ComplexOrder

private abbrev LocalMatrix := Matrix Bool Bool ℂ

/-- Single-qubit basis change Z to Z, X to Z, or Y to Z.
The global phase of the Hadamard is chosen to keep its entries rational over i. -/
private def frame (a : Fin 3) : LocalMatrix := Matrix.of fun i j =>
  let h : ℂ := ⟨1/2, 1/2⟩
  match a.val with
  | 0 => if i = j then 1 else 0
  | 1 => if i && j then -h else h
  | _ => if j then (if i then Complex.I * h else -(Complex.I * h)) else h

private def rotateLabel (a : Fin 3) (x : Local) : Local :=
  match a.val, x.1.val with
  | 0,_ => x
  | 1,0 => (1,x.2)
  | 1,1 => (0,x.2)
  | 1,_ => (2,!x.2)
  | _,0 => (1,x.2)
  | _,1 => (2,x.2)
  | _,_ => (0,x.2)

private lemma rotate_axis (a : Fin 3) (x : Local) : (rotateLabel a x).1 = 0 ↔ x.1 = a := by
  obtain ⟨k,s⟩ := x
  fin_cases a <;> fin_cases k <;> cases s <;> decide

set_option maxHeartbeats 4000000 in
private lemma local_action (a : Fin 3) (x : Local) :
    frame a * Matrix.of (localDensity x) * (frame a)ᴴ =
    Matrix.of (localDensity (rotateLabel a x)) := by
  obtain ⟨k,s⟩ := x
  ext i j
  fin_cases a <;> fin_cases k <;> cases s <;> cases i <;> cases j <;>
    norm_num [Matrix.mul_apply,Fintype.sum_bool,Matrix.conjTranspose_apply,frame,rotateLabel,
      localDensity,Complex.ext_iff,Complex.mul_re,Complex.mul_im,
      Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.star_def, map_ofNat]

private lemma local_frame_unitary (a : Fin 3) : frame a * (frame a)ᴴ = 1 := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    norm_num [Matrix.mul_apply,Fintype.sum_bool,Matrix.conjTranspose_apply,frame,
      Matrix.one_apply,Complex.ext_iff,Complex.mul_re,Complex.mul_im,Complex.star_def]

private def tensor {n : ℕ} (M : Fin n → LocalMatrix) : Mat n :=
  Matrix.of fun b c => ∏ i, M i (b i) (c i)

private lemma tensor_mul {n : ℕ} (M N : Fin n → LocalMatrix) :
    tensor M * tensor N = tensor (fun i => M i * N i) := by
  ext b c
  simp only [tensor, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private lemma tensor_adjoint {n : ℕ} (M : Fin n → LocalMatrix) :
    (tensor M)ᴴ = tensor (fun i => (M i)ᴴ) := by
  ext b c
  simp [tensor, Matrix.conjTranspose_apply]

private lemma tensor_one (n : ℕ) : tensor (fun _ : Fin n => (1 : LocalMatrix)) = 1 := by
  classical
  ext x y
  by_cases h : x=y
  · subst y; simp [tensor]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := Function.ne_iff.mp h
    simp only [tensor, Matrix.of_apply, Matrix.one_apply_ne h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

private def globalFrame {n : ℕ} (a : Fin n → Fin 3) : Mat n :=
  tensor fun i => frame (a i)

private theorem frame_unitary {n : ℕ} (a : Fin n → Fin 3) :
    globalFrame a ∈ Matrix.unitaryGroup (Bits n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change tensor (fun i => frame (a i)) * (tensor (fun i => frame (a i)))ᴴ = 1
  simp only [tensor_adjoint,tensor_mul,local_frame_unitary,tensor_one]

private theorem frame_action {n : ℕ} (a : Fin n → Fin 3) (x : Probe n) :
    globalFrame a * input x * (globalFrame a)ᴴ = input (fun i => rotateLabel (a i) (x i)) := by
  change tensor _ * tensor (fun i => Matrix.of (localDensity (x i))) * (tensor _)ᴴ =
    tensor (fun i => Matrix.of (localDensity (rotateLabel (a i) (x i))))
  simp only [tensor_adjoint,tensor_mul,local_action]

private def rotateMap {n : ℕ} (U : Mat n) : Map n where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [mul_add,add_mul]
  map_smul' c X := by simp

private theorem rotated_CPTP {n : ℕ} (F : Map n) (hF : CPTP F) (U : Mat n)
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) : CPTP (F.comp (rotateMap U)) := by
  constructor
  · intro X
    rw [LinearMap.comp_apply,hF.1]
    change (U * X * Uᴴ).trace = X.trace
    have hu : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
    rw [Matrix.trace_mul_cycle,hu,Matrix.one_mul]
  · intro d X hX
    classical
    let L := ProductPauliWitness.ancillaLift (Fin d) U
    have h : amplify (F.comp (rotateMap U)) X = amplify F (L * X * Lᴴ) := by
      ext ⟨i,b⟩ ⟨j,c⟩
      simp only [amplify,Matrix.of_apply,LinearMap.comp_apply]
      apply congrArg (fun Y : Mat n => F Y b c)
      ext u v
      exact (ProductPauliWitness.ancillaLift_sandwich U X i j u v).symm
    rw [h]
    exact hF.2 d _ (hX.mul_mul_conjTranspose_same L)

private def axisChannel {n : ℕ} (a : Fin n → Fin 3) (f : Bool) : Map n :=
  (ProductPauliWitness.channelMap f).comp (rotateMap (globalFrame a))

private theorem axis_channel_detection {n : ℕ} (a : Fin n → Fin 3) (x : Probe n) :
    axisChannel a false (input x) ≠ axisChannel a true (input x) ↔ axisWin x a := by
  change ProductPauliWitness.channel false (globalFrame a * input x * (globalFrame a)ᴴ) ≠
      ProductPauliWitness.channel true (globalFrame a * input x * (globalFrame a)ᴴ) ↔ _
  rw [frame_action, ProductPauliWitness.different_on_probe]
  simp only [rotate_axis,axisWin,funext_iff]
  exact forall_congr' (fun _ => eq_comm)

/-- Every normalized input distribution admits a pair of distinct physical
channels with detection probability at most 3 to the power -n. -/
theorem physical_channel_upper {n : ℕ} (hn : 0 < n) (p : Probe n → ℝ) (hp : ∑ x, p x = 1) :
    ∃ F G : Map n, CPTP F ∧ CPTP G ∧ F ≠ G ∧
      (∑ x : Probe n, if F (input x) ≠ G (input x) then p x else 0) ≤ 1 / (3:ℝ)^n := by
  classical
  obtain ⟨a,ha⟩ := axis_game_upper p hp
  have ht (f : Bool) : CPTP (axisChannel a f) :=
    rotated_CPTP _ (witness_CPTP hn f) _ (frame_unitary a)
  refine ⟨axisChannel a false, axisChannel a true, ht false, ht true, ?_, ?_⟩
  · intro he
    let x : Probe n := fun i => (a i,true)
    exact (axis_channel_detection a x).mpr rfl (DFunLike.congr_fun he (input x))
  · unfold mass at ha
    simpa only [axis_channel_detection] using ha
end AxisChannels

section PhysicalGames
open ProductPauliDensity ProductPauliSharp PauliGrid Matrix
open scoped Matrix

/-- Relative unitaries differing from the identity by more than global phase. -/
def QuantumUnitary (n : ℕ) := {U : Mat n //
    U ∈ Matrix.unitaryGroup (Bits n) ℂ ∧ ¬∃ z : ℂ, U = z • (1 : Mat n)}

/-- Two distinct CPTP maps on the same register. -/
def ChannelPair (n : ℕ) := {P : Map n × Map n // CPTP P.1 ∧ CPTP P.2 ∧ P.1 ≠ P.2}

def unitaryHit {n : ℕ} (x : Probe n) (U : QuantumUnitary n) : Prop :=
  U.val * input x * U.valᴴ ≠ input x

def channelHit {n : ℕ} (x : Probe n) (P : ChannelPair n) : Prop :=
  P.val.1 (input x) ≠ P.val.2 (input x)

theorem unitary_physical_minimax (n : ℕ) (hn : 0<n) :
    IsGreatest (guarantees (@unitaryHit n)) (((5^n-1 : ℕ) : ℝ) / 6^n) := by
  classical
  constructor
  · refine ⟨uniform _, fun x => by simp [uniform], uniform_sum _, ?_⟩
    intro U
    have hu1 : (1 : Mat n) ∈ Matrix.unitaryGroup (Bits n) ℂ := (Matrix.unitaryGroup _ _).one_mem
    have h := ProductPauliDetection.normalized_unitaries_mod_phase hn hu1 U.prop.1 U.prop.2
    simp only [one_mul, Matrix.conjTranspose_one, mul_one] at h
    rw [uniform_mass]
    have hc : Fintype.card (Probe n) = 6^n := by simp [Probe,Local]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rintro r ⟨p,hpos,hp,hv⟩
    let e := PauliNormalization.labels n
    have hre : ∑ w, p (e w) = 1 := (e.sum_comp p).trans hp
    obtain ⟨U,hU,hneq,hdet⟩ := physical_unitary_upper hn (fun w => p (e w))
      (fun w => hpos (e w)) hre
    have h := hv ⟨U,hU,hneq⟩
    unfold mass at h
    rw [← e.sum_comp] at h
    apply h.trans
    convert hdet using 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases htest : U * ray x * Uᴴ = ray x <;> simp [unitaryHit,e,ray] at htest ⊢

theorem channel_physical_minimax (n : ℕ) (hn : 0<n) :
    IsGreatest (guarantees (@channelHit n)) (1 / (3:ℝ)^n) := by
  classical
  constructor
  · refine ⟨uniform _, fun x => by simp [uniform], uniform_sum _, ?_⟩
    intro P
    have h := distinct_maps_detected _ _ P.prop.2.2
    rw [uniform_mass]
    have hc : Fintype.card (Probe n) = 6^n := by simp [Probe,Local]
    rw [hc, Nat.cast_pow, Nat.cast_ofNat]
    have b : 1 / (3:ℝ)^n = 2^n/6^n := by
      rw [show (6:ℝ) = 3*2 by norm_num,mul_pow]
      field_simp
    rw [b]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rintro r ⟨p,_,hp,hv⟩
    obtain ⟨F,G,hF,hG,hne,hd⟩ := physical_channel_upper hn p hp
    apply (hv ⟨(F,G),hF,hG,hne⟩).trans
    unfold mass
    convert hd using 1
    apply Finset.sum_congr rfl
    intro x _
    by_cases htest : F (input x) = G (input x) <;> simp [channelHit,htest]
/-- The ideal unitary is fixed before the tester chooses its distribution. -/
def ReferenceChannel {n : ℕ} (T : Mat n) := {F : Map n //
    CPTP F ∧ ∃ X, F X ≠ T * X * Tᴴ}

def referenceHit {n : ℕ} (T : Mat n) (x : Probe n) (F : ReferenceChannel T) : Prop :=
  F.val (input x) ≠ T * input x * Tᴴ

private theorem conjugation_injective {n : ℕ} {T : Mat n}
    (hT : T ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    Function.Injective (fun X : Mat n => T * X * Tᴴ) := by
  intro X Y h
  have ht : Tᴴ * T = 1 := Matrix.mem_unitaryGroup_iff'.mp hT
  have undo (Z : Mat n) : Tᴴ * (T * Z * Tᴴ) * T = Z := by
    calc
      _ = (Tᴴ * T) * Z * (Tᴴ * T) := by simp [Matrix.mul_assoc]
      _ = _ := by rw [ht,Matrix.one_mul,Matrix.mul_one]
  have eq := congrArg (fun Z : Mat n => Tᴴ * Z * T) h
  exact (undo X).symm.trans (eq.trans (undo Y))

theorem reference_physical_minimax {n : ℕ} (hn : 0<n) (T : Mat n)
    (hT : T ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    IsGreatest (guarantees (referenceHit T)) (((5^n-1 : ℕ) : ℝ) / 6^n) := by
  classical
  constructor
  · refine ⟨uniform _, fun x => by simp [uniform], uniform_sum _, ?_⟩
    intro F
    have h := ProductPauliChoi.cptp_reference_lower hn hT F.prop.1 F.prop.2
    rw [uniform_mass]
    have hc : Fintype.card (Probe n) = 6^n := by simp [Probe,Local]
    rw [hc,Nat.cast_pow,Nat.cast_ofNat]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  · rintro r ⟨p,hpos,hp,hv⟩
    apply (unitary_physical_minimax n hn).2
    refine ⟨p,hpos,hp,?_⟩
    intro U
    have h1 : (1 : Mat n) ∈ Matrix.unitaryGroup (Bits n) ℂ := (Matrix.unitaryGroup _ _).one_mem
    have hh := ProductPauliDetection.normalized_unitaries_mod_phase hn h1 U.prop.1 U.prop.2
    have hd : ∃ X : Mat n, U.val * X * U.valᴴ ≠ X := by
      by_contra! hz
      have he : count (fun x : Probe n => U.val * input x * U.valᴴ ≠ input x) = 0 := by
        simp [count,hz]
      simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,he] at hh
      have hpow : 1 < 5^n := one_lt_pow₀ (by decide) (by omega)
      omega
    let K : Unit → Mat n := fun _ => T * U.val
    have hTU : T * U.val ∈ Matrix.unitaryGroup (Bits n) ℂ := (Matrix.unitaryGroup _ _).mul_mem hT U.prop.1
    have hK : PauliComparison.Complete K := by
      simpa [K, PauliComparison.Complete] using Matrix.mem_unitaryGroup_iff'.mp hTU
    let F := ProductPauliChoi.krausMap K
    have act (X : Mat n) : F X = T * (U.val * X * U.valᴴ) * Tᴴ := by
      simp [F,ProductPauliChoi.krausMap,PauliComparison.channel,K,Matrix.mul_assoc]
    have iffHit (X : Mat n) : F X ≠ T * X * Tᴴ ↔ U.val * X * U.valᴴ ≠ X := by
      rw [act]
      exact not_congr (conjugation_injective hT).eq_iff
    have hneq : ∃ X, F X ≠ T * X * Tᴴ := by
      obtain ⟨X,hX⟩ := hd
      exact ⟨X,(iffHit X).mpr hX⟩
    let P : ReferenceChannel T := ⟨F, ProductPauliChoi.kraus_cptp K hK, hneq⟩
    have h := hv P
    unfold mass at h ⊢
    convert h using 1
    apply Finset.sum_congr rfl
    intro x _
    have ih : referenceHit T x P ↔ unitaryHit x U := iffHit _
    by_cases ht : unitaryHit x U <;> simp [ih,ht]

end PhysicalGames

#print axioms reference_physical_minimax
#print axioms unitary_physical_minimax
#print axioms channel_physical_minimax
#print axioms physical_channel_upper
#print axioms physical_unitary_upper
#print axioms marked_game_upper
#print axioms axis_game_upper
#print axioms marked_minimax
#print axioms axis_minimax
end
end PauliMinimax
