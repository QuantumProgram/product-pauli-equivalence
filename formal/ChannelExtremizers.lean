import PauliMinimax

/-! Equality cases for the minimum distance of the Pauli-input channel test.
Equality forces each nonzero first-site section to be the signed copy of its
opposite. Iteration selects exactly one full-weight Pauli coefficient. -/
namespace ProductPauliExtremizers
open Finset ProductPauliDensity Matrix
open scoped BigOperators ComplexOrder
noncomputable section

abbrev Axes (n : ℕ) := Fin n → Fin 3

def signEntry (a : Fin 3) (r : Local) : ℂ :=
  if r.1 = a then (if r.2 then 1 else -1) else 0

def axisValue {n : ℕ} (a : Axes n) (u : Probe n) : ℂ := ∏ i, signEntry (a i) (u i)

private lemma count_filter {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    PauliGrid.count p = (univ.filter p).card := by
  classical
  unfold PauliGrid.count
  apply congrArg Finset.card
  ext i
  simp

private def prepend {n : ℕ} (r : Local) : Mat n →ₗ[ℂ] Mat (n+1) where
  toFun X := Matrix.of fun i j => localDensity r (i 0) (j 0) * X (Fin.tail i) (Fin.tail j)
  map_add' X Y := by ext i j; simp [mul_add]
  map_smul' c X := by ext i j; simp [mul_left_comm]

private theorem prefixed_input {n : ℕ} (r : Local) (u : Probe n) :
    prepend r (input u) = input (Fin.cons r u) := by
  ext i j
  simp [prepend,input,Fin.prod_univ_succ,Fin.tail]

private theorem site_pair_sum (a : Fin 3) (i j : Bool) :
    localDensity (a,true) i j + localDensity (a,false) i j = if i=j then 1 else 0 := by
  fin_cases a <;> cases i <;> cases j <;> norm_num [localDensity] <;> ring

private theorem prefix_pair_sum {n : ℕ} (a b : Fin 3) (X : Mat n) :
    prepend (a,true) X + prepend (a,false) X = prepend (b,true) X + prepend (b,false) X := by
  ext i j
  simp only [Matrix.add_apply,prepend,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
    ← add_mul,site_pair_sum]

private def weight {n m : ℕ} (D : Mat n →ₗ[ℂ] Mat m) : ℕ :=
  PauliGrid.count (fun u : Probe n => D (input u) ≠ 0)

private theorem weight_lower {n m : ℕ} {D : Mat n →ₗ[ℂ] Mat m} (h : D ≠ 0) :
    2^n ≤ weight D := by
  simpa [weight] using distinct_maps_detected D 0 h

private theorem weight_slices {n m : ℕ} (D : Mat (n+1) →ₗ[ℂ] Mat m) :
    weight D = ∑ r : Local, weight (D.comp (prepend r)) := by
  classical
  unfold weight
  rw [PauliGrid.count_eq_sum,PauliGrid.sum_cons]
  apply Finset.sum_congr rfl
  intro r _
  rw [PauliGrid.count_eq_sum]
  simp only [LinearMap.comp_apply,prefixed_input]

/-- A minimum-weight word can have only two nonzero first-site slices.
Their opposite signs and common axis follow from the three equal pair sums. -/
private lemma two_slices {V : Type*} [AddCommGroup V] (v : Local → V)
    (nonzero : ∃ r, v r ≠ 0)
    (pair : ∀ a b : Fin 3, v (a,true)+v (a,false) = v (b,true)+v (b,false))
    (hc : PauliGrid.count (fun r => v r ≠ 0) ≤ 2) :
    ∃ a : Fin 3, v (a,true) ≠ 0 ∧ v (a,false) = -v (a,true) ∧
      ∀ r, r.1 ≠ a → v r = 0 := by
  classical
  let S := univ.filter fun r : Local => v r ≠ 0
  have hS : S.card ≤ 2 := by
    rw [count_filter (fun r => v r ≠ 0)] at hc
    exact hc
  have hc' : (S.image Prod.fst).card ≤ 2 := (Finset.card_image_le).trans hS
  obtain ⟨b,hb⟩ : ∃ b : Fin 3, b ∉ S.image Prod.fst := by
    by_contra! h
    have he : S.image Prod.fst = univ := Finset.eq_univ_of_forall h
    simp [he] at hc'
  have zero (s : Bool) : v (b,s) = 0 := by
    by_contra hs
    exact hb (Finset.mem_image.mpr ⟨(b,s),by simpa [S] using hs,rfl⟩)
  have neg (a : Fin 3) : v (a,false) = -v (a,true) := by
    have h := pair a b
    rw [zero,zero,add_zero] at h
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h)
  obtain ⟨⟨a,s⟩,hs⟩ := nonzero
  have hp : v (a,true) ≠ 0 := by cases s <;> simp_all
  have hm : v (a,false) ≠ 0 := by simpa [neg] using hp
  have he : ({(a,true),(a,false)} : Finset Local) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl|rfl <;> simp_all [S]
    · simpa using hS
  refine ⟨a,hp,neg a,?_⟩
  intro r hr
  by_contra h
  have hmem : r ∈ S := by simpa [S] using h
  rw [← he] at hmem
  rcases Finset.mem_insert.mp hmem with h1|h2
  · exact hr (congrArg Prod.fst h1)
  · exact hr (congrArg Prod.fst (Finset.mem_singleton.mp h2))

private theorem equality_on_grid {n m : ℕ} (D : Mat n →ₗ[ℂ] Mat m) (hc : weight D = 2^n) :
    ∃ a : Axes n, ∃ H : Mat m, H ≠ 0 ∧ ∀ u, D (input u) = axisValue a u • H := by
  classical
  induction n with
  | zero =>
    have hpositive : 0 < (univ.filter fun u : Probe 0 => D (input u) ≠ 0).card := by
      rw [← count_filter]
      change 0 < weight D
      simp [hc]
    obtain ⟨u,hu⟩ := Finset.card_pos.mp hpositive
    refine ⟨Fin.elim0,D (input u),(Finset.mem_filter.mp hu).2,?_⟩
    intro x
    simp [axisValue,Subsingleton.elim x u]
  | succ n ih =>
    let v : Local → (Mat n →ₗ[ℂ] Mat m) := fun r => D.comp (prepend r)
    let c := fun r => weight (v r)
    let S := univ.filter (fun r => v r ≠ 0)
    have htotal : ∑ r, c r = 2^(n+1) := (weight_slices D).symm.trans hc
    have hne : ∃ r, v r ≠ 0 := by
      by_contra! hv
      simp [c,hv,weight,PauliGrid.count] at htotal
      exact (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)) htotal.symm
    have hpairs (a b : Fin 3) : v (a,true)+v (a,false) = v (b,true)+v (b,false) := by
      ext X i j
      change (D (prepend (a,true) X) + D (prepend (a,false) X)) i j =
        (D (prepend (b,true) X) + D (prepend (b,false) X)) i j
      rw [← map_add, ← map_add, prefix_pair_sum a b]
    have hcard : PauliGrid.count (fun r => v r ≠ 0) ≤ 2 := by
      have hmul : S.card * 2^n ≤ ∑ r, c r := calc
        _ = ∑ _r ∈ S, 2^n := by simp
        _ ≤ ∑ r ∈ S, c r := Finset.sum_le_sum fun r hr => weight_lower ((Finset.mem_filter.mp hr).2)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      rw [htotal,pow_succ,mul_comm (2^n)] at hmul
      rw [count_filter]
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    obtain ⟨a,hp,hm,hrest⟩ := two_slices v hne hpairs hcard
    have hn : v (a,false) ≠ 0 := by simpa [hm] using hp
    have ht : c (a,true) + c (a,false) ≤ 2^(n+1) := calc
      _ = ∑ r ∈ ({(a,true),(a,false)} : Finset Local), c r := by simp
      _ ≤ ∑ r, c r := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = _ := htotal
    have hwp := weight_lower hp
    have hwn := weight_lower hn
    change 2^n ≤ c (a,true) at hwp
    change 2^n ≤ c (a,false) at hwn
    have he : weight (v (a,true)) = 2^n := by change c (a,true) = 2^n; rw [pow_succ] at ht; omega
    obtain ⟨tail,H,hH,hval⟩ := ih (v (a,true)) he
    refine ⟨Fin.cons a tail,H,hH,?_⟩
    intro x
    rw [← Fin.cons_self_tail x,← prefixed_input]
    change v (x 0) (input (Fin.tail x)) = _
    simp only [axisValue, Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,← smul_smul]
    change v (x 0) (input (Fin.tail x)) =
      signEntry a (x 0) • (axisValue tail (Fin.tail x) • H)
    rw [← hval]
    by_cases haxis : (x 0).1 = a
    · obtain ⟨k,s,h⟩ : ∃ k s, x 0 = (k,s) := ⟨_,_,rfl⟩
      rw [h] at haxis ⊢
      change k = a at haxis
      subst k
      cases s <;> simp [signEntry,hm]
    · simp [signEntry,haxis,hrest _ haxis]

/-- The standard local Pauli operator on the chosen Z, X or Y axis. -/
def localPauli (a : Fin 3) : Matrix Bool Bool ℂ :=
  Matrix.of (localDensity (a,true)) - Matrix.of (localDensity (a,false))

def pauliString {n : ℕ} (a : Axes n) : Mat n :=
  Matrix.of fun i j => ∏ h, localPauli (a h) (i h) (j h)

private lemma local_coefficient (a : Fin 3) (r : Local) :
    (∑ i : Bool, ∑ j : Bool, localPauli a i j * localDensity r j i) = signEntry a r := by
  obtain ⟨k,s⟩ := r
  fin_cases a <;> fin_cases k <;> cases s <;>
    norm_num [localPauli,localDensity,signEntry,Fintype.sum_bool,Complex.ext_iff,
      Complex.mul_re,Complex.mul_im,Complex.div_re,Complex.div_im,Complex.normSq_apply]

theorem pauli_expectation {n : ℕ} (a : Axes n) (u : Probe n) :
    (pauliString a * input u).trace = axisValue a u := by
  classical
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,pauliString,input,Matrix.of_apply,axisValue]
  let q := fun (k : Fin n) (b c : Bool) => localPauli (a k) b c * localDensity (u k) c b
  have hinner (i : Bits n) :
      (∑ j : Bits n, ∏ k, q k (i k) (j k)) = ∏ k, ∑ j : Bool, q k (i k) j :=
    (Fintype.prod_sum (f := fun k j => q k (i k) j)).symm
  simp_rw [← Finset.prod_mul_distrib]
  change (∑ i : Bits n, ∑ j : Bits n, ∏ k, q k (i k) (j k)) = _
  simp_rw [hinner]
  rw [← Fintype.prod_sum (f := fun k i => ∑ j : Bool, q k i j)]
  simp only [q,local_coefficient]

private def coefficientMap {n m : ℕ} (a : Axes n) (H : Mat m) : Mat n →ₗ[ℂ] Mat m where
  toFun X := (pauliString a * X).trace • H
  map_add' X Y := by simp [mul_add,add_smul]
  map_smul' c X := by simp [smul_smul]

private theorem grid_ext {n m : ℕ} {D E : Mat n →ₗ[ℂ] Mat m}
    (h : ∀ u : Probe n, D (input u) = E (input u)) : D = E := by
  by_contra he
  have hl := distinct_maps_detected D E he
  simp [h,PauliGrid.count] at hl

private lemma full_axis {n : ℕ} (a : Axes n) (x : Probe n) :
    axisValue a x ≠ 0 ↔ PauliMinimax.axisWin x a := by
  classical
  simp only [axisValue,Finset.prod_ne_zero_iff,Finset.mem_univ,forall_const,
    PauliMinimax.axisWin, funext_iff]
  apply forall_congr'
  intro i
  by_cases h : (x i).1 = a i
  · cases s : (x i).2 <;> simp [signEntry,h,s]
  · simp [signEntry,h,Ne.symm h]

/-- For linear maps between arbitrary n-input and m-output qubit registers,
minimum support is equivalent to reading a single full-weight Pauli string. -/
theorem linear_extremizers {n m : ℕ} (F G : Mat n →ₗ[ℂ] Mat m) :
    PauliGrid.count (fun u : Probe n => F (input u) ≠ G (input u)) = 2^n ↔
    ∃ a : Axes n, ∃ H : Mat m, H ≠ 0 ∧
      ∀ X, F X - G X = (pauliString a * X).trace • H := by
  classical
  have hc : PauliGrid.count (fun u : Probe n => F (input u) ≠ G (input u)) = weight (F-G) := by
    unfold weight PauliGrid.count
    apply congrArg Finset.card
    ext u
    simp [sub_ne_zero]
  rw [hc]
  constructor
  · intro h
    obtain ⟨a,H,hH,hgrid⟩ := equality_on_grid (F-G) h
    have he : F-G = coefficientMap a H := grid_ext (fun u => by
      simpa [coefficientMap,pauli_expectation] using hgrid u)
    exact ⟨a,H,hH,fun X => DFunLike.congr_fun he X⟩
  · rintro ⟨a,H,hH,ha⟩
    rw [← PauliMinimax.axis_degree a]
    unfold weight PauliGrid.count
    apply congrArg Finset.card
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ,true_and,LinearMap.sub_apply,ha,
      pauli_expectation,smul_ne_zero_iff,full_axis]
    exact ⟨And.left,fun hx => ⟨hx,hH⟩⟩

private theorem channel_positive {n : ℕ} {F : ProductPauliSharp.Map n}
    (h : ProductPauliSharp.CPTP F) {X : Mat n} (hX : X.PosSemidef) : (F X).PosSemidef := by
  let Y : Matrix (Fin 1 × Bits n) (Fin 1 × Bits n) ℂ := X.submatrix Prod.snd Prod.snd
  have hp := h.2 1 Y (hX.submatrix Prod.snd)
  exact hp.submatrix (Prod.mk (0 : Fin 1))

/-- Physical equality cases. The coefficient is a nonzero traceless Hermitian
operator, as obtained by subtracting the two outputs on one positive probe. -/
theorem cptp_extremizers {n : ℕ} (F G : ProductPauliSharp.Map n)
    (hF : ProductPauliSharp.CPTP F) (hG : ProductPauliSharp.CPTP G) :
    PauliGrid.count (fun u : Probe n => F (input u) ≠ G (input u)) = 2^n ↔
    ∃ a : Axes n, ∃ H : Mat n, H ≠ 0 ∧ H.IsHermitian ∧ H.trace = 0 ∧
      ∀ X, F X - G X = (pauliString a * X).trace • H := by
  rw [linear_extremizers]
  constructor
  · rintro ⟨a,H,hH,he⟩
    let u : Probe n := fun i => (a i,true)
    have val : axisValue a u = 1 := by simp [axisValue,signEntry,u]
    have h := he (input u)
    rw [pauli_expectation,val,one_smul] at h
    refine ⟨a,H,hH,?_,?_,he⟩
    · rw [← h]
      exact (channel_positive hF (PauliNormalization.positive u)).isHermitian.sub
        (channel_positive hG (PauliNormalization.positive u)).isHermitian
    · rw [← h,Matrix.trace_sub,hF.1,hG.1,sub_self]
  · rintro ⟨a,H,hH,_,_,he⟩
    exact ⟨a,H,hH,he⟩

#print axioms linear_extremizers
#print axioms cptp_extremizers

end
end ProductPauliExtremizers
