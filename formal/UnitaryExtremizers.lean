import UnitaryDetection

/-! Equality in the unitary-reference bound for two unitary programs.
The relative unitary has one eigenvalue on the hyperplane orthogonal to a
marked product Pauli ray and a different eigenvalue on the ray itself. -/
namespace ProductPauliExtremizers
open Finset Matrix PauliGrid PauliIsometry PauliComparison
open ProductPauli (Bits)
open ProductPauliDetection
open scoped BigOperators

variable {n : ℕ}

abbrev singleK (W : Mat n) : Family Unit n := fun _ => W

private theorem single_iso {W : Mat n} (hW : W ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    Isometry (singleK W) := by
  apply isometry_of_complete
  simpa [Complete,singleK] using Matrix.mem_unitaryGroup_iff'.mp hW

noncomputable def detected (W : Mat n) : ℕ := count (fun x : Word n =>
    output (singleK W) (probe x) ≠ pureDensity (probe x))

private theorem count_misses {W : Mat n} (hW : W ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    detected W = count (fun x => ¬Miss (singleK W) x) := by
  unfold detected
  congr 1
  funext x
  simp [miss_iff_output (single_iso hW)]

/-- At equality there is a missed ray for which every orthogonal grid ray is missed. -/
theorem orthogonal_misses (hn : 3 ≤ n) {W : Mat n} (hW : W ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (hs : ¬ScalarFamily (singleK W)) (he : detected W = 5^n-1) :
    ∃ w : Word n, Miss (singleK W) w ∧ ∀ x : Word n,
      ip (probe x) (probe w)=0 → Miss (singleK W) x := by
  classical
  let K := singleK W
  have hIso : Isometry K := single_iso hW
  have hcnt : count (fun x => ¬Miss K x) = 5^n-1 := (count_misses hW).symm.trans he
  have hp : 0 < 5^n := pow_pos (by decide) n
  have hmany : ¬∃ u, ∀ x : Word n, Miss K x → Sector K (probe x) u := by
    rintro ⟨u,hu⟩
    have h := count_one_sector hs hu
    change 5^n ≤ count (fun x => ¬Miss K x) at h
    omega
  have hmiss : ∃ x, Miss K x := by
    by_contra! h
    exact hmany ⟨0, fun x hx => (h x hx).elim⟩
  obtain ⟨x0,u,hu⟩ := hmiss
  let M := univ.filter (Miss K)
  let A := M.filter (fun x => Sector K (probe x) u)
  let B := M.filter (fun x => ¬Sector K (probe x) u)
  have hm {x : Word n} (hx : x ∈ M) : Miss K x := (Finset.mem_filter.mp hx).2
  have hA : A.Nonempty := ⟨x0, by simpa [A,M] using And.intro (show Miss K x0 from ⟨u,hu⟩) hu⟩
  have hB : B.Nonempty := by
    by_contra h
    apply hmany
    refine ⟨u, fun x hx => ?_⟩
    by_contra hx'
    exact h ⟨x,by simpa [B,M] using And.intro hx hx'⟩
  let f := PauliDetection.flipWord n
  let T := B.map f.toEmbedding
  have hT : T.Nonempty := hB.map
  have hcross : ProductPauliCross.Cross A T := by
    intro x hx y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hm',hn'⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,hv⟩ := hm hm'
    apply (orthogonal_iff x t).mp
    by_contra h
    have huv := sector_unique hIso (Finset.mem_filter.mp hx).2 hv h
    exact hn' (huv ▸ hv)
  have hab : A.card+B.card=M.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have hcounts : M.card + count (fun x => ¬Miss K x) = 6^n := by
    have hfilter : count (fun x => ¬Miss K x) = (univ.filter (fun x => ¬Miss K x)).card := by
      unfold count
      congr 1
      ext x
      simp
    rw [hfilter]
    calc
      _ = (univ : Finset (Word n)).card := Finset.filter_card_add_filter_neg_card_eq_card _
      _ = _ := by simp [Word]
  have htcard : T.card = B.card := Finset.card_map _
  have heq : A.card+T.card+5^n=6^n+1 := by omega
  rcases (ProductPauliCross.cross_equality_iff n hn A T hA hT hcross).mp heq with h|h
  · obtain ⟨w,hw,ht⟩ := h
    have ha : w ∈ A := by simp [hw]
    refine ⟨w,hm (Finset.mem_filter.mp ha).1,?_⟩
    intro x hx
    obtain ⟨i,hi⟩ := (orthogonal_iff x w).mp hx
    have hx' : f x ∈ T := by
      rw [ht,ProductPauliCross.mem_neighborhood]
      exact ⟨i,by change mate (x i)=w i; simp [hi]⟩
    obtain ⟨y,hy,hyx⟩ := Finset.mem_map.mp hx'
    have eq : y=x := f.injective hyx
    exact eq ▸ hm (Finset.mem_filter.mp hy).1
  · obtain ⟨v,ht,ha⟩ := h
    have hv : v ∈ T := by simp [ht]
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
    refine ⟨w,hm (Finset.mem_filter.mp hw).1,?_⟩
    intro x hx
    have hx' : x ∈ A := by
      rw [ha,ProductPauliCross.mem_neighborhood]
      exact (orthogonal_iff x w).mp hx
    exact hm (Finset.mem_filter.mp hx').1

private theorem local_bridge : ∀ a b : Fin 6, ∃ c : Fin 6, a ≠ mate c ∧ b ≠ mate c := by decide

private theorem central_sector {K : Family Unit n} (hK : Isometry K) (w : Word n)
    (hw : ∀ x, ip (probe x) (probe w)=0 → Miss K x) (hn : 0<n) :
    ∃ u, ∀ x, ip (probe x) (probe w)=0 → Sector K (probe x) u := by
  classical
  let t : Word n := fun i => mate (w i)
  have ht : ip (probe t) (probe w)=0 := (orthogonal_iff t w).mpr ⟨⟨0,hn⟩,rfl⟩
  obtain ⟨u,hu⟩ := hw t ht
  refine ⟨u,fun x hx => ?_⟩
  obtain ⟨i,hi⟩ := (orthogonal_iff x w).mp hx
  let z : Word n := fun j => if j=i then mate (w j) else (local_bridge (x j) (t j)).choose
  have hz : ip (probe z) (probe w)=0 := (orthogonal_iff z w).mpr ⟨i,by simp [z]⟩
  obtain ⟨v,hv⟩ := hw z hz
  obtain ⟨q,hq⟩ := hw x hx
  have hxz : ip (probe x) (probe z) ≠ 0 := by
    intro h
    obtain ⟨j,hj⟩ := (orthogonal_iff x z).mp h
    by_cases he : j=i
    · subst j; simp [z,hi] at hj; exact ne_mate _ hj.symm
    · exact (local_bridge (x j) (t j)).choose_spec.1 (by simpa [z,he] using hj)
  have htz : ip (probe t) (probe z) ≠ 0 := by
    intro h
    obtain ⟨j,hj⟩ := (orthogonal_iff t z).mp h
    by_cases he : j=i
    · subst j; simp [z,t] at hj; exact ne_mate _ hj.symm
    · exact (local_bridge (x j) (t j)).choose_spec.2 (by simpa [z,he] using hj)
  exact (sector_unique hK hq hv hxz).trans (sector_unique hK hu hv htz).symm ▸ hq


open ProductPauliDensity (localDensity input)
open PauliNormalization (labels localEquiv normalized_input)

noncomputable def ray (w : Word n) : Mat n := input (labels n w)

private def basisWord (w : Word n) (b : Bits n) : Word n :=
  fun i => if b i then mate (w i) else w i

private theorem complement_pair (r : Fin 6) (a b : Bool) :
    localDensity (localEquiv (mate r)) a b + localDensity (localEquiv r) a b =
      if a=b then 1 else 0 := by
  have flip (s : Fin 6) : localEquiv (mate s) = ((localEquiv s).1, !(localEquiv s).2) := by
    fin_cases s <;> rfl
  rw [flip]
  obtain ⟨c,d⟩ := localEquiv r
  fin_cases c <;> cases d <;> cases a <;> cases b <;> norm_num [localDensity] <;> ring

/-- Sum of the projectors onto the basis obtained by toggling each local ray
with its orthogonal mate. -/
theorem basis_resolution (w : Word n) : ∑ b : Bits n, ray (basisWord w b) = 1 := by
  classical
  ext i j
  simp only [Matrix.sum_apply,ray,input, Matrix.of_apply]
  change (∑ b : Bits n, ∏ k, localDensity (localEquiv (if b k then mate (w k) else w k)) (i k) (j k)) = _
  rw [← Fintype.prod_sum (f := fun k (z : Bool) =>
    localDensity (localEquiv (if z then mate (w k) else w k)) (i k) (j k))]
  simp_rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, if_false, if_true, complement_pair]
  by_cases h : i=j
  · subst j; simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨k,hk⟩ : ∃ k, i k≠j k := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private theorem sector_ray {W : Mat n} {w : Word n} {u : Unit → ℂ}
    (h : Sector (singleK W) (probe w) u) : W * ray w = u () • ray w := by
  have hv : W *ᵥ probe w = u () • probe w := funext (h ())
  have hp : pureDensity (probe w) = Matrix.vecMulVec (probe w) (star (probe w)) := rfl
  simp only [ray,normalized_input,hp,Matrix.mul_smul, Matrix.mul_vecMulVec,hv,Matrix.smul_vecMulVec]
  exact smul_comm _ _ _

private theorem sector_norm {W : Mat n} (hW : W ∈ Matrix.unitaryGroup (Bits n) ℂ)
    {w : Word n} {u : Unit → ℂ} (h : Sector (singleK W) (probe w) u) :
    star (u ()) * u () = 1 := by
  have hi := single_iso hW (probe w) (probe w)
  have hv : W *ᵥ probe w = u () • probe w := funext (h ())
  apply mul_right_cancel₀ (self_nonzero w)
  rw [one_mul]
  calc
    _ = ip (u () • probe w) (u () • probe w) := by
      unfold ip
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul, map_mul,Complex.star_def]
      ring
    _ = ip (probe w) (probe w) := by simpa [singleK,hv] using hi

/-- The spectral expression uses two distinct unit-modulus eigenvalues.
Factoring the first out gives a marked phase gate up to global phase. -/
def MarkedPhase (W : Mat n) : Prop := ∃ (w : Word n) (a b : ℂ),
  star a * a=1 ∧ star b * b=1 ∧ a≠b ∧ W=a • 1 + (b-a) • ray w

theorem extremal_is_marked (hn : 3 ≤ n) {W : Mat n}
    (hW : W ∈ Matrix.unitaryGroup (Bits n) ℂ) (hs : ¬ScalarFamily (singleK W))
    (he : detected W = 5^n-1) : MarkedPhase W := by
  classical
  obtain ⟨w,⟨v,hv⟩,hw⟩ := orthogonal_misses hn hW hs he
  obtain ⟨u,hu⟩ := central_sector (single_iso hW) w hw (by omega)
  let zero : Bits n := fun _ => false
  have hzero : basisWord w zero = w := by funext i; simp [basisWord,zero]
  have ho {b : Bits n} (hb : b ≠ zero) : ip (probe (basisWord w b)) (probe w)=0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hb
    apply (orthogonal_iff _ _).mpr
    refine ⟨i,?_⟩
    cases hx : b i <;> simp [basisWord,hx,zero] at *
  have hone : (fun _ => true : Bits n) ≠ zero := by
    intro h
    exact Bool.noConfusion (congrFun h ⟨0,by omega⟩)
  have hmat : W = (u ()) • (1 : Mat n) + (v () - u ()) • ray w := by
    calc
      W = W * (∑ b : Bits n, ray (basisWord w b)) := by rw [basis_resolution,Matrix.mul_one]
      _ = ∑ b : Bits n, (u () • ray (basisWord w b) +
            (if b=zero then (v () - u ()) • ray w else 0)) := by
        rw [Matrix.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        by_cases hb : b=zero
        · subst b
          rw [if_pos rfl,hzero,sector_ray hv,sub_smul]
          rw [add_comm,sub_add_cancel]
        · simp [hb, sector_ray (hu _ (ho hb))]
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.smul_sum, basis_resolution]; simp
  have hne : u () ≠ v () := by
    intro huv
    have hh : W=u () • (1 : Mat n) := by simpa [huv] using hmat
    apply hs
    refine ⟨u,fun k i j => ?_⟩
    cases k
    change W i j = _
    by_cases h : i=j <;> simp [hh,h]
  exact ⟨w,u (),v (),sector_norm hW (hu _ (ho hone)),sector_norm hW hv,hne,hmat⟩


private theorem ray_action (w x : Word n) :
    ray w *ᵥ probe x =
      ((ip (probe w) (probe w))⁻¹ * ip (probe w) (probe x)) • probe w := by
  have hp : pureDensity (probe w) = Matrix.vecMulVec (probe w) (star (probe w)) := rfl
  rw [ray,normalized_input,Matrix.smul_mulVec,hp,Matrix.vecMulVec_mulVec]
  funext i
  simp [ip,Pi.smul_apply,MulOpposite.smul_eq_mul_unop, dotProduct]
  ring

private theorem phase_action {W : Mat n} {w : Word n} {a b : ℂ}
    (h : W = a • 1 + (b-a) • ray w) {x : Word n}
    (hx : x=w ∨ ip (probe x) (probe w)=0) : Miss (singleK W) x := by
  rcases hx with rfl|hx
  · refine ⟨fun _ => b,fun k i => ?_⟩
    change (W *ᵥ probe x) i = _
    simp [h,Matrix.add_mulVec,Matrix.smul_mulVec,ray_action,self_nonzero,sub_mul]
  · have hz : ip (probe w) (probe x)=0 := by rw [← ip_conj,hx,map_zero]
    refine ⟨fun _ => a,fun k i => ?_⟩
    change (W *ᵥ probe x) i = _
    simp [h,Matrix.add_mulVec,Matrix.smul_mulVec,ray_action,hz]

theorem marked_attains (hn : 0<n) {W : Mat n} (hW : W ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (hs : ¬ScalarFamily (singleK W)) (hp : MarkedPhase W) : detected W = 5^n-1 := by
  classical
  obtain ⟨w,a,b,_,_,_,he⟩ := hp
  apply le_antisymm _ (identity_lower hn (single_iso hW) hs)
  change detected W ≤ 5^n-1
  rw [count_misses hW]
  let v : Word n := fun i => mate (w i)
  let S := ProductPauliCross.neighborhood v
  have hw : w ∉ S := by
    intro hw
    obtain ⟨i,hi⟩ := (ProductPauliCross.mem_neighborhood _ _).mp hw
    exact ne_mate _ hi
  have hc := ProductPauliCross.neighborhood_card v
  have hc' : (Sᶜ.erase w).card = 5^n-1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hw), Finset.card_compl]
    simp only [S,Word,Fintype.card_fun,Fintype.card_fin]
    omega
  rw [← hc']
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx
  refine Finset.mem_erase.mpr ⟨fun h => hx (phase_action he (Or.inl h)), Finset.mem_compl.mpr ?_⟩
  intro hm
  apply hx
  apply phase_action he (Or.inr _)
  exact (orthogonal_iff x w).mpr ((ProductPauliCross.mem_neighborhood x v).mp hm)

private theorem relative_count {U V : Mat n} (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) :
    count (fun x : ProductPauliDensity.Probe n => V * input x * Vᴴ ≠ U * input x * Uᴴ) =
      detected (Uᴴ * V) := by
  have h := PauliNormalization.count_normalized U (singleK V)
  have hc := comparison_count (K := singleK V) hU
  simpa [detected,align,channel,singleK] using h.trans hc.symm

private theorem relative_nonscalar {U V : Mat n} (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (hne : ¬∃ z : ℂ, V=z • U) : ¬ScalarFamily (singleK (Uᴴ * V)) := by
  rintro ⟨u,hu⟩
  have hs : Uᴴ * V = u () • (1 : Mat n) := by
    ext i j
    by_cases h : i=j <;> simpa [singleK,h] using hu () i j
  apply hne
  refine ⟨u (),?_⟩
  calc
    V = (U * Uᴴ) * V := by rw [(show U*Uᴴ=1 from Matrix.mem_unitaryGroup_iff.mp hU), Matrix.one_mul]
    _ = U * (u () • (1 : Mat n)) := by rw [Matrix.mul_assoc,hs]
    _ = _ := by rw [Matrix.mul_smul,Matrix.mul_one]

/-- Complete equality classification on normalized inputs for a pair of unitary
programs, using matrix inequivalence up to global phase. -/
theorem normalized_extremizers_iff (hn : 3 ≤ n) {U V : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Bits n) ℂ) (hV : V ∈ Matrix.unitaryGroup (Bits n) ℂ)
    (hne : ¬∃ z : ℂ, V=z • U) :
    count (fun x : ProductPauliDensity.Probe n => V * input x * Vᴴ ≠ U * input x * Uᴴ) = 5^n-1 ↔
      MarkedPhase (Uᴴ * V) := by
  rw [relative_count hU]
  have hu : Uᴴ ∈ Matrix.unitaryGroup (Bits n) ℂ := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hw := (Matrix.unitaryGroup (Bits n) ℂ).mul_mem hu hV
  have hs := relative_nonscalar hU hne
  exact ⟨extremal_is_marked hn hw hs,marked_attains (by omega) hw hs⟩

#print axioms extremal_is_marked
#print axioms normalized_extremizers_iff
end ProductPauliExtremizers
