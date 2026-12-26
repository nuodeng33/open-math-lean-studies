module

public import StructureCompetition.SemiGeometry.Crossing

/-! Projection onto the parameters is open on each complete derivative sign cell. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Polynomial
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {B : Finset (Param E)} {p : Param E} {x : E} {t : ℝ}

def Moves (B : Finset (Param E)) (x : E) (t : ℝ) :=
  ∀ V ∈ 𝓝 t, ∀ᶠ y in 𝓝 x, ∀ b, Match B (point x) t (point y) b →
    ∃ a ∈ V, Match B (point x) t (point y) a

omit [FiniteDimensional ℝ E] in
lemma match_add {y : E} {a : ℝ} (h : Match B (point x) t (point y) a)
    (hp : SameSign (value (point x) t p) (value (point y) a p)) :
    Match (insert p B) (point x) t (point y) a := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hq
  · exact hp
  exact h q hq

lemma moves_insert (hf : Full B) (hd : derivative p ∈ B) (ih : Moves B x t) :
    Moves (insert p B) x t := by
  intro V hv
  by_cases hz : value (point x) t p = 0
  · by_cases hn : value (point x) t (derivative p) = 0
    · filter_upwards [ih V hv] with y hy
      intro b hb
      have h' := hb.mono (Finset.subset_insert p B)
      obtain ⟨a,ha,ha'⟩ := hy b h'
      refine ⟨a,ha,match_add ha' ?_⟩
      rw [fixed_on_cell hf hd ha' h' hn]
      exact hb p (Finset.mem_insert_self _ _)
    obtain ⟨l,r,ht,hi,h⟩ := cross_limits hz hn hv
    filter_upwards [ih (Ioo l r) (Ioo_mem_nhds ht.1 ht.2),h] with y hy hc
    intro b hb
    have h' := hb.mono (Finset.subset_insert p B)
    obtain ⟨a,ha,ha'⟩ := hy b h'
    have hb0 := (hb p (Finset.mem_insert_self _ _)).zero.mp hz
    exact ⟨b,hi (trapped hf hd hn ha' h' ha hb0 hc.1 hc.2),hb⟩
  obtain ⟨U,hu,W,hw,hs⟩ := mem_nhds_prod_iff.mp (sign_near (value_joint p) hz)
  filter_upwards [hu,ih (V ∩ W) (inter_mem hv hw)] with y hy hy'
  intro b hb
  obtain ⟨a,ha,ha'⟩ := hy' b (hb.mono (Finset.subset_insert p B))
  exact ⟨a,ha.1,match_add ha' (hs (show (y,a) ∈ U ×ˢ W from ⟨hy,ha.2⟩))⟩

theorem moves (hf : Full B) (x : E) (t : ℝ) : Moves B x t := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hp : ∃ p ∈ B, 0 < p.natDegree
    · obtain ⟨q,hq,hq'⟩ := hp
      obtain ⟨p,hp,hb⟩ := Finset.exists_max_image B natDegree ⟨q,hq⟩
      have hl := hq'.trans_le (hb q hq)
      have hd : derivative p ≠ p :=
        fun he => (natDegree_derivative_lt hl.ne').ne (congrArg natDegree he)
      have hc : Full (B.erase p) := by
        intro u hu
        have hu' := (Finset.mem_erase.mp hu).2
        refine Finset.mem_erase.mpr ⟨fun e => ?_,hf u hu'⟩
        have h := natDegree_derivative_le u
        rw [e] at h
        have := hb u hu'
        omega
      have hh := moves_insert hc (Finset.mem_erase.mpr ⟨hd,hf p hp⟩)
        (ih (B.erase p) (Finset.erase_ssubset hp) hc)
      rwa [Finset.insert_erase hp] at hh
    intro V hv
    refine Eventually.of_forall fun y b h => ⟨t,mem_of_mem_nhds hv,?_⟩
    intro p hp'
    have hh := h p hp'
    have e := eq_C_of_natDegree_eq_zero (show p.natDegree = 0 from
      Nat.eq_zero_of_not_pos (fun h => hp ⟨p,hp',h⟩))
    rw [e] at hh ⊢
    simpa only [value,map_C,eval_C] using hh

end

end StructureCompetition.SemiGeometry
