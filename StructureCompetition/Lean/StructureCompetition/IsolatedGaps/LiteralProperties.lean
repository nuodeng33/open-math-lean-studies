module

public import StructureCompetition.IsolatedGaps.Allow

/-! Semialgebraicity and input symmetries for the exact extension rule. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Set
open scoped Polynomial
noncomputable section

def fromBasic (l : Level) (c : ℝ) (n : ℕ) (Y : ℝ[X]) :=
  ∃ V, Basic l c V ∧ Output V n Y

theorem fromBasic_iff (l : Level) (c : ℝ) (n : ℕ) (Y : ℝ[X]) :
    fromBasic l c n Y ↔ ∃ k x, allow l c k x ∧ Output (candidate l k x) n Y := by
  constructor
  · rintro ⟨V,h,hv⟩
    obtain ⟨k,x,hk,rfl⟩ := basic_iff.mp h
    exact ⟨k,x,hk,hv⟩
  rintro ⟨k,x,hk,hv⟩
  exact ⟨_,basic_iff.mpr ⟨k,x,hk,rfl⟩,hv⟩

theorem semi_fromBasic (l : Level) (c : ℝ) (n d : ℕ) :
    Semi (fun x => x ∈ saturate d (fromBasic l c n)) := by
  apply semi_saturate
  simp only [fromBasic_iff]
  apply Semi.some_finite
  intro k
  have hv : VariableReg (fun x : VectorAt d × Space l => candidate l k x.2) :=
    (var_candidate l k).pull PMap.snd
  have hh := semi_output n hv (m := l.degree) (fun x => candidate_bounded l k x.2)
    (make_rows.pull PMap.fst) (make_short.pull Prod.fst)
  exact (((allow_semi l c k).preimage PMap.snd).and hh).exists_vector

theorem literal_semi (l : Level) (c : ℝ) : Semi (fun x => x ∈ literal l c) := by
  refine (semi_base l c).or ?_
  cases l
  · exact Semi.const False
  · exact Semi.const False
  exact semi_fromBasic .six c 2 56

variable {l : Level} {c a : ℝ} {x : VectorAt l.degree}

theorem literal_input (h : x ∈ literal l c) (ha : a ≠ 0) (b : ℝ) :
    input l.degree a b x ∈ literal l c := by
  rcases h with h|h
  · exact Or.inl (saturate_input h ha b)
  right
  cases l
  · exact (Set.notMem_empty _ h).elim
  · exact (Set.notMem_empty _ h).elim
  exact saturate_input (P := fromBasic .six c 2) h ha b

theorem literal_line (h : x ∈ literal l c) : HasLine (literal l c) x := by
  have hd : 4 < l.degree := by have := l.degree_pos;omega
  rcases h with h|h
  · apply HasLine.mono _ subset_union_left
    refine saturated_line (P := InImage l c) hd ?_ h
    rintro p ⟨V,hv,hp⟩ q hq
    exact ⟨V,hv,V.add_mem hp (hv.early hq)⟩
  apply HasLine.mono _ subset_union_right
  cases l
  · exact (Set.notMem_empty _ h).elim
  · exact (Set.notMem_empty _ h).elim
  refine saturated_line (P := fromBasic .six c 2) hd ?_ h
  rintro p ⟨V,hv,W,hw,hp⟩ q hq
  exact ⟨V,hv,W,hw,W.add_mem hp (program_contains hw (hv.early hq))⟩

theorem literal_closed_semi (l : Level) (c : ℝ) :
    Semi (fun x => x ∈ (literalCone l c).carrier) :=
  (SemiGeometry.semi_closure (literal_semi l c)).preimage
    (PMap.linear (readCoeffs l.degree).toLinearEquiv.toLinearMap)

end

end StructureCompetition.IsolatedGaps
