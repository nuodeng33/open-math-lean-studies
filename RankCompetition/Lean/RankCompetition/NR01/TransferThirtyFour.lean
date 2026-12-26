module

public import RankCompetition.NR01.TransferThirtyPair
public import RankCompetition.NR01.TransferThirtyOutside
public import RankCompetition.NR01.TransferThirtyOrder

/-! A consecutive block of four is impossible. The two
ends use the same label to leave the block, leaving only
one label for two moves whose endpoints would interlace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

namespace Block

variable {F : System} (P : Block F)

lemma common_exit (hc : P.C = {0,1,2,3}) :
    ∃ k ∈ P.rest, F.X.Step 0 29 k ∧ F.X.Step 3 4 k := by
  have ht : P.Touch := ⟨0,P.zero,by rw [hc];decide⟩
  obtain ⟨z,hz⟩ := P.reflect.advance
  obtain ⟨k,_,_,hy,_,hk⟩ := P.reflect.gate hz
  have he : z = 4 := by
    rcases P.forward ht (by rw [hc];decide) hz with ⟨h,_⟩|⟨_,h⟩
    · rw [hc] at h
      exact False.elim ((by decide : ({0,1,2,3}:Finset Site) ≠ {0,1,2}) h)
    exact h
  subst z
  have hu : F.X.Step 0 29 k := hk
  have hv : k ∉ F.Y.mask 27 := hy
  have hr := P.outside P.zero (by rw [hc];decide) hu
  have hm : 3 ∈ P.C := by rw [hc];decide
  obtain ⟨w,hw⟩ := F.X.next (P.absent hr hm)
  have hh := P.along hm (show 27 ∈ P.D from P.reflect_d.mp (P.reflect.member hz)) hw
  rw [(zeros (3+27)).mpr (.inl (by decide)),F.Y.off.mp hv,mul_zero,mul_zero,zero_add] at hh
  have hw' : w = 4 := (by decide : ∀ i : Site, (3:Site) ≠ i →
    (i+27 = 0 ∨ i+27 = 1) → i = 4) w hw.ne ((zeros _).mp hh)
  exact ⟨k,hr,hu,hw' ▸ hw⟩

lemma no_four (hc : P.C = {0,1,2,3}) : False := by
  obtain ⟨k,hk,h₀,h₃⟩ := P.common_exit hc
  have h₁ : 1 ∈ P.C := by rw [hc];decide
  have h₂ : 2 ∈ P.C := by rw [hc];decide
  have h₄ : 3 ∈ P.C := by rw [hc];decide
  obtain ⟨l,u,v,hu,hv,hul,hur,hvl,hvr⟩ := P.two_moves h₁
  obtain ⟨m,x,y,hx,hy,hxl,hxr,hyl,hyr⟩ := (P.move h₂).two_moves
    ((P.move_c h₂).mpr h₄)
  have hw : F.X.Step 2 (x+2) m := hx
  have hz : F.X.Step 3 (y+2) m := hy
  have hl := P.outside P.zero (by rw [hc];simp only [mem_insert,mem_singleton,Fin.ext_iff];omega) hu
  have hm := P.outside h₄ (by
    rw [hc];simp only [mem_insert,mem_singleton,Fin.ext_iff,Fin.val_add];omega) hz
  have hlk : l ≠ k := by
    rintro rfl
    have he := congrArg Fin.val (hu.unique h₀)
    omega
  have hmk : m ≠ k := by
    rintro rfl
    have he := congrArg Fin.val (hz.unique h₃)
    rw [Fin.val_add] at he
    omega
  have hs : ({k,l}:Finset Label) ⊆ P.rest := insert_subset hk (singleton_subset_iff.mpr hl)
  have he : ({k,l}:Finset Label) = P.rest := eq_of_subset_of_card_le hs (by
    rw [P.rest_card,hc,card_pair hlk.symm];decide)
  rw [← he,mem_insert,mem_singleton] at hm
  have hml := hm.resolve_left hmk
  rw [hml] at hw
  exact P.ordered h₁ h₂ hv hw (by omega) (by rw [Fin.val_add];omega)

end Block

end RankCompetition.NR01.Odd.Thirty
