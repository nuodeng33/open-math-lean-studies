module

public import StructureCompetition.BinaryMode.TieVariation

/-! The diagonal of any silent variation is scalar on the whole tie space. -/

@[expose] public section

namespace StructureCompetition.BinaryMode
open TensorProduct Filter Topology Set Module
open scoped RealInnerProductSpace TensorProduct
noncomputable section

variable {m k n : ℕ} {T : Tensor m n} {D : Tensor k n}
  {B : Domain n →L[ℝ] Domain n}

private theorem domain_inner_sq_zero (A : Domain n →L[ℝ] Domain n) : ⟪(0:Domain n),A 0⟫=0 :=
  inner_zero_left _

theorem tied_rescale {A : Tensor m n} {a : ℝ}
    (h : ∀ u, Tied A u → ⟪row A u,B (row A u)⟫=a)
    {u : Vec m} (he : ‖row A u‖^2=‖u‖^2) :
    ⟪row A u,B (row A u)⟫=a*‖u‖^2 := by
  by_cases hu : u=0
  · rw [hu,show row A 0=0 from map_zero _,domain_inner_sq_zero B,norm_zero]
    ring
  have hi := h _ (normalize_tied hu he)
  rw [row_smul,map_smul,domain_inner_smul,dsmul_right] at hi
  rw [←hi]
  field_simp [norm_ne_zero_iff.mpr hu]

theorem tied_cross (hn : 0<n) (hw : Whole T D) (h : ThirdOrder T)
    (hb : Supported T D B) {u : Vec m} {v : Vec k}
    (hu : ‖row T u‖^2=‖u‖^2) (hv : ‖row D v‖^2=‖v‖^2) :
    ⟪row T u,B (row D v)⟫ + ⟪row D v,B (row T u)⟫=0 := by
  by_cases h₁ : u=0
  · rw [h₁,show row T 0=0 from map_zero _,map_zero]
    exact (add_eq_zero_iff_eq_neg.mpr (by
      have he : ⟪(0:Domain n),B (row D v)⟫=0 := inner_zero_left _
      have he' : ⟪row D v,(0:Domain n)⟫=0 := inner_zero_right _
      rw [he,he',neg_zero]))
  by_cases h₂ : v=0
  · rw [h₂,show row D 0=0 from map_zero _,map_zero]
    have he : ⟪(0:Domain n),B (row T u)⟫=0 := inner_zero_left _
    have he' : ⟪row T u,(0:Domain n)⟫=0 := inner_zero_right _
    rw [he,he',add_zero]
  have he := (all_tied hn hw h hb (normalize_tied h₁ hu) (normalize_tied h₂ hv)).2
  rw [row_smul,row_smul,map_smul,map_smul,domain_inner_smul,domain_inner_smul,
    dsmul_right,dsmul_right] at he
  field_simp [norm_ne_zero_iff.mpr h₁,norm_ne_zero_iff.mpr h₂] at he
  simpa only [mul_zero] using he

theorem tie_scalar (hn : 0<n) (hm : n≤m) (hw : Whole T D) (h : ThirdOrder T)
    (hd : D≠0) (hb : Supported T D B) :
    ∃ a : ℝ, ∀ z, offset T D z=0 → ⟪z,B z⟫=a*‖z‖^2 := by
  obtain ⟨u,v,hu,hv⟩ := paired_ties hn hm hw h hd
  let a := ⟪row D v,B (row D v)⟫
  have hT : ∀ w, Tied T w → ⟪row T w,B (row T w)⟫=a :=
    fun _ wh => (all_tied hn hw h hb wh hv).1
  have hD : ∀ w, Tied D w → ⟪row D w,B (row D w)⟫=a :=
    fun _ wh => (all_tied hn hw h hb hu wh).1.symm.trans (hT _ hu)
  refine ⟨a,fun z hz => ?_⟩
  have hx := chosen_image hn hm hw h hz
  have hy := hidden_image hn hm hw h z
  have hs : ‖z‖^2=‖T z‖^2+‖D z‖^2 := by
    have he := offset_sq T D z
    rw [hz,inner_zero_left] at he
    exact (sub_eq_zero.mp he.symm).symm
  have he := (sub_eq_zero.mp ((offset_apply T D z).symm.trans hz)).symm
  have dadd' (a b c : Domain n) : ⟪a,b+c⟫=⟪a,b⟫+⟪a,c⟫ := inner_add_right a b c
  conv_lhs => rw [he,map_add,dadd,dadd',dadd']
  rw [hs,tied_rescale hT hx,tied_rescale hD hy]
  linarith only [tied_cross hn hw h hb hx hy]

end
end StructureCompetition.BinaryMode
