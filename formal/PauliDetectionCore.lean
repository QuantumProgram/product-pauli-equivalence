import PauliIsometry

namespace PauliDetection
open Finset Matrix PauliGrid PauliIsometry
open ProductPauli (Bits)
open scoped BigOperators
variable {n : ℕ} {E : Type*} [Fintype E]

def flipWord (n : ℕ) : Word n ≃ Word n where
  toFun x := fun i => mate (x i)
  invFun x := fun i => mate (x i)
  left_inv _ := funext fun _ => mate_mate _
  right_inv _ := funext fun _ => mate_mate _

theorem detected_lower_of_cross (n : ℕ) (K : Family E n)
    (hIso : Isometry K) (hdiff : ¬ScalarFamily K)
    (hc : ∀ A B : Finset (Word n), A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ y ∈ B, ∃ i, x i=y i) → A.card+B.card+5^n ≤ 6^n+1) :
    5^n-1 ≤ count (fun x : Word n => output K (probe x) ≠ pureDensity (probe x)) := by
  classical
  have goal_eq : count (fun x : Word n => output K (probe x) ≠ pureDensity (probe x)) =
      count (fun x : Word n => ¬Miss K x) := by
    congr 1
    funext x
    simp [miss_iff_output hIso]
  rw [goal_eq]
  by_cases hsector : ∃ u, ∀ x : Word n, Miss K x → Sector K (probe x) u
  · obtain ⟨u,hu⟩ := hsector
    exact (Nat.sub_le _ _).trans (count_one_sector hdiff hu)
  have hmiss : ∃ x, Miss K x := by
    by_contra! he
    exact hsector ⟨0, fun x h => (he x h).elim⟩
  obtain ⟨x0,u,hu⟩ := hmiss
  let M := univ.filter (Miss K)
  let A := M.filter (fun x => Sector K (probe x) u)
  let B := M.filter (fun x => ¬Sector K (probe x) u)
  have hA : A.Nonempty := ⟨x0, by simpa [A,M] using And.intro (show Miss K x0 from ⟨u,hu⟩) hu⟩
  have hB : B.Nonempty := by
    by_contra h
    apply hsector
    refine ⟨u, fun x hx => ?_⟩
    by_contra hx'
    exact h ⟨x, by simpa [B,M] using And.intro hx hx'⟩
  let B' := B.map (flipWord n).toEmbedding
  have hB' : B'.Nonempty := hB.map
  have hcross : ∀ x ∈ A, ∀ y ∈ B', ∃ i, x i = y i := by
    intro x hx y hy
    obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp ht
    obtain ⟨v,hv⟩ := (Finset.mem_filter.mp hm).2
    apply (orthogonal_iff x t).mp
    by_contra hh
    have huv := sector_unique hIso (Finset.mem_filter.mp hx).2 hv hh
    exact hn (huv ▸ hv)
  have hcap := hc A B' hA hB' hcross
  have hBcard : B'.card=B.card := Finset.card_map _
  have hab : A.card+B.card = M.card := Finset.filter_card_add_filter_neg_card_eq_card _
  have hm : M.card + count (fun x => ¬ Miss K x) = 6^n := by
    have hfilter : count (fun x => ¬Miss K x) = (univ.filter (fun x => ¬Miss K x)).card := by
      unfold count
      congr 1
      ext x
      simp
    rw [hfilter]
    calc
      _ = (univ : Finset (Word n)).card := Finset.filter_card_add_filter_neg_card_eq_card _
      _ = _ := by simp [Word]
  omega

end PauliDetection
