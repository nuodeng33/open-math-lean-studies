import KSFinalSAdaptive

namespace KSFinal
noncomputable section
namespace Signal
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ}
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


variable (hd : d≠0)

/-- The verdict asks only whether a single new charge allows any strict
    improvement over 1/2, even with unbounded finite compositions. -/
def decides (n : ℕ) := ∃ T : Tree n, ∀ M∈equivariant (system hd) 0,
  T.verdict M ↔ wins d M

theorem more (n : ℕ) (h : decides hd n) : decides hd (n+1) := by
  obtain ⟨T,hT⟩ := h
  exact ⟨.ask 0 (fun _ => T),fun M hm => hT M hm⟩

theorem sixty_four : decides hd 64 := by
  obtain ⟨B⟩ := ((system hd).nine_center χ skew (system_adj hd) (by decide) (by decide)).2.2
  have he : Module.finrank ℚ Encoding=Module.finrank ℚ (Fin 64 → ℚ) := by
    rw [coordinate_count]
    simp
  obtain ⟨e⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he
  obtain ⟨T,hT⟩ := probe_linear (e.toLinearMap.comp (encode hd B))
  refine ⟨T,?_⟩
  intro M hm
  rw [hT,read_criterion hd B M hm,LinearMap.comp_apply]
  exact (show e (encode hd B M)=0 ↔ encode hd B M=0 from
    ⟨fun h' => e.injective (h'.trans (map_zero e).symm),fun h' => by rw [h',map_zero]⟩).not

theorem necessary (h : 0<d) (n : ℕ) (ht : decides hd n) : 64≤n := by
  obtain ⟨T,hT⟩ := ht
  obtain ⟨L,hL⟩ := silent T
  have he : ∀ M∈equivariant (system hd) 0, L M=0 → ¬wins d M := by
    intro M hm hz hm'
    exact zero_fails hd ((hT 0 (equivariant (system hd) 0).zero_mem).mp
      ((hL M hz).mp ((hT M hm).mpr hm')))
  simpa using rank_bound hd h L he

/-- This bound concerns the full rational intertwining operator space.
    It does not assert necessity of 64 scalar tests on alternating charges. -/
theorem exact_cost (h : 0<d) (n : ℕ) : decides hd n ↔ 64≤n := by
  refine ⟨necessary hd h n,?_⟩
  intro hn
  induction hn with
  | refl => exact sixty_four hd
  | step _ ih => exact more hd _ ih

variable {I : Type} {K : I → IntermediateField ℚ ℝ} (F : FamilyData K d)
    (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)

theorem packet_test [Nonempty I] (h : 0<d) (hf : F.all)
    (W : Set Packet) (hw : ∀ p∈W, Layer.passes F p) :
    observable F W ↔ ∃ p∈W, encode hd B (Quartic.read p)≠0 := by
  rw [(selection F h hf W hw).2.2.2.2,F.common_eq (F.all_complete hf)]
  constructor
  · rintro ⟨p,hp,hm⟩
    exact ⟨p,hp,fun he => hm ((zero_test hd B _
      (common_equivariant F h hf p (hw p hp))).mp he)⟩
  rintro ⟨p,hp,hm⟩
  exact ⟨p,hp,fun he => hm ((zero_test hd B _
      (common_equivariant F h hf p (hw p hp))).mpr he)⟩

end Signal
end
end KSFinal
