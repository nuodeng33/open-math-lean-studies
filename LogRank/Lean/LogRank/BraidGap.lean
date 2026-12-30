module

public import LogRank.BracketUniversal

/-! Keep the one-sided error for every direction, including directions
whose positive region is arbitrarily small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

open LogRank.Bracket

variable [Fintype Y]

theorem insertions (hw : finrank ℝ W ≤ k)
    {Z : Finset Y} (hZ : Z.card+k ≤ width r s k)
    (hz : ∀ (u : ↥(traces W univ)) (p : ↥(pool W k)),
      Fintype.card Y ≤ 2*s*(u.val \ lower p.val).card → ∃ j ∈ Z, j ∈ u.val \ lower p.val) :
    ∃ D : Finset (Finset Y), D.card ≤ amount r s k ∧
      ∀ v ∈ W, ∃ A ∈ D, A ⊆ region v ∧
        2*s*(region v \ A).card < Fintype.card Y := by
  obtain ⟨T,hT,ht⟩ := exists_sensor W
  let S := Z ∪ T
  have hc : S.card ≤ width r s k :=
    (card_union_le ..).trans ((Nat.add_le_add_left (hT.trans hw) _).trans hZ)
  obtain ⟨D,hD,hd,he⟩ := total (ht.mono (P:=S) subset_union_right le_rfl) hw
  refine ⟨D.image lower,?_,?_⟩
  · apply (card_image_le.trans hd).trans
    unfold amount breadth
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  intro v hv
  obtain ⟨a,ha,hb⟩ := he v hv
  have hb' : 2*s*(region v \ lower a).card < Fintype.card Y := by
    by_contra! h
    have hv' : region v ∈ traces W univ := by simpa using trace_mem hv univ
    obtain ⟨j,hj,hj'⟩ := hz ⟨_,hv'⟩ ⟨_,hD ha⟩ h
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hj'
    have hjs : j ∈ S := mem_union_left _ hj
    exact hi' ((hb.agree _ hjs).mpr (in_region.mp hi))
  exact ⟨_,mem_image_of_mem _ ha,hb.2.1,hb'⟩

theorem sampling [Nonempty Y] (hr : 2 ≤ r) (hk : k ≤ r) (hp : 0 < k) (hs : s ≤ r) (hs₀ : 0 < s)
    (hw : finrank ℝ W ≤ k) :
    ∃ D : Finset (Finset Y), D.card ≤ amount (64*r) s k ∧
      ∀ v ∈ W, ∃ A ∈ D, A ⊆ region v ∧
        2*s*(region v \ A).card < Fintype.card Y := by
  have h (S : Finset Y) (hS : S.card ≤ probes r s k) :
      (Flips.cut S (gaps W k)).card ≤ (probes r s k + 1)^power k :=
    (gap_count hw S).trans (Nat.pow_le_pow_left (Nat.add_le_add_right hS 1) _)
  obtain ⟨T,hT,ht⟩ := Flips.net (by omega : 0 < 2*s) (gaps W k) h
    (economical hr hk hp hs)
  exact insertions hw ((Nat.add_le_add_right hT k).trans (room r s k))
    (fun u p => ht (u,p))

end LogRank.Braid
