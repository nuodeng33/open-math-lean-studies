module

public import LogRank.BracketTotal

/-! A fixed finite family provides a large subset of every large
strict positive set. Each inclusion is exact on the whole domain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bracket

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
open Echo
variable {W W' : Submodule ℝ (Y → ℝ)} {S P : Finset Y} {v w : Y → ℝ}


variable [Fintype Y] [Nonempty Y]

def width (r s k : ℕ) := 2*s*bits r k + k
def amount (r s k : ℕ) := breadth (width r s k) k

omit [Nonempty Y] in
theorem complete (hw : finrank ℝ W ≤ k)
    {Z : Finset Y} (hZ : Z.card+k ≤ width r s k)
    (hz : ∀ (u : ↥(traces W univ)) (p : ↥(pool W k)),
      Fintype.card Y ≤ 2*s*(u.val \ lower p.val).card → ∃ j ∈ Z, j ∈ u.val \ lower p.val) :
    ∃ D : Finset (Finset Y), D.card ≤ amount r s k ∧
      (∀ A ∈ D, Fintype.card Y ≤ 2*s*A.card) ∧
      ∀ v ∈ W, Fintype.card Y ≤ s*(region v).card → ∃ A ∈ D, A ⊆ region v := by
  obtain ⟨T,hT,ht⟩ := exists_sensor W
  let S := Z ∪ T
  have hc : S.card ≤ width r s k :=
    (card_union_le ..).trans ((Nat.add_le_add_left (hT.trans hw) _).trans hZ)
  obtain ⟨D,hD,hd,he⟩ := total (ht.mono (P:=S) subset_union_right le_rfl) hw
  let C := (D.image lower).filter fun A => Fintype.card Y ≤ 2*s*A.card
  refine ⟨C,?_,fun A h => (mem_filter.mp h).2,?_⟩
  · apply ((card_filter_le ..).trans (card_image_le.trans hd)).trans
    unfold amount breadth
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  intro v hv hh
  obtain ⟨a,ha,hb⟩ := he v hv
  have hb' : 2*s*(region v \ lower a).card < Fintype.card Y := by
    by_contra! h
    have hv' : region v ∈ traces W univ := by simpa using trace_mem hv univ
    obtain ⟨j,hj,hj'⟩ := hz ⟨_,hv'⟩ ⟨_,hD ha⟩ h
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hj'
    have hjs : j ∈ S := mem_union_left _ hj
    exact hi' ((hb.agree _ hjs).mpr (in_region.mp hi))
  have hu := Nat.mul_le_mul_left s (card_le_card_sdiff_add_card
    (s := region v) (t := lower a))
  rw [mul_add] at hu
  rw [mul_assoc] at hb'
  refine ⟨lower a,mem_filter.mpr ⟨mem_image_of_mem _ ha,?_⟩,hb.2.1⟩
  rw [mul_assoc]
  omega

theorem inner (hn : Fintype.card Y ≤ 2^r) (hw : finrank ℝ W ≤ k) (hs : 0 < s) :
    ∃ D : Finset (Finset Y), D.card ≤ amount r s k ∧
      (∀ A ∈ D, Fintype.card Y ≤ 2*s*A.card) ∧
      ∀ v ∈ W, Fintype.card Y ≤ s*(region v).card → ∃ A ∈ D, A ⊆ region v := by
  let B (p : ↥(traces W univ) × ↥(pool W k)) := p.1.val \ lower p.2.val
  obtain ⟨z,hz⟩ := hit B (by positivity : 0 < 2*s) (pool_limit hn hw)
  have h₀ : (univ.image z).card ≤ 2*s*bits r k := by
    simpa only [card_univ,Fintype.card_fin] using card_image_le (s := univ) (f := z)
  refine complete hw (Nat.add_le_add_right h₀ k) ?_
  intro u p h
  obtain ⟨j,hj⟩ := hz (u,p) h
  exact ⟨z j,mem_image_of_mem z (mem_univ _),hj⟩

end LogRank.Bracket
