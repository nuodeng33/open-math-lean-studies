module

public import StructureCompetition.PencilSelection.ReducedPair

/-!
# The simultaneous distance before taking closure

PAIR-OBSTRUCTION.md, opening and §5. Use one actual program for
both approximants. Membership imposes the 24 cap on the output
polynomials themselves, before forming any distance or limit.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Joint24 (f g : ℝ[X]) : Prop :=
  f.natDegree ≤ 24 ∧ g.natDegree ≤ 24 ∧ ∃ V, Program initial 6 V ∧ f ∈ V ∧ g ∈ V

def jointImage : Set (Ambient × Ambient) :=
  {z | ∃ f g, Joint24 f g ∧ z = (coefficients f,coefficients g)}

def rho24 (f g : ℝ[X]) := Metric.infDist (coefficients f,coefficients g) jointImage

def fixedImage (V : Reg) : Set Ambient := image (V ⊓ belowRow 24)

def fixedCost (V : Reg) (f g : ℝ[X]) :=
  max (Metric.infDist (coefficients f) (fixedImage V))
    (Metric.infDist (coefficients g) (fixedImage V))

theorem joint_nonempty : jointImage.Nonempty := by
  have hh (n : ℕ) : Program initial n initial := by
    induction n with
    | zero => exact Program.start
    | succ _ ih => exact program_pad ih
  exact ⟨_,0,0,⟨by simp,by simp,initial,hh 6,initial.zero_mem,initial.zero_mem⟩,rfl⟩

theorem fixed_mem {V : Reg} {x : Ambient} :
    x ∈ fixedImage V ↔ ∃ f ∈ V, f.natDegree ≤ 24 ∧ coefficients f = x := by
  constructor
  · intro hx
    obtain ⟨f,hf,rfl⟩ := Submodule.mem_map.mp hx
    exact ⟨f,hf.1,below_iff.mp hf.2,rfl⟩
  rintro ⟨f,hf,hd,rfl⟩
  exact Submodule.mem_map.mpr ⟨f,⟨hf,below_iff.mpr hd⟩,rfl⟩

theorem fixed_nonempty (V : Reg) : (fixedImage V).Nonempty :=
  ⟨coefficients 0,fixed_mem.mpr ⟨0,V.zero_mem,by simp,rfl⟩⟩

variable {V : Reg} {f g p q : ℝ[X]}

theorem Joint24.bounds (h : Joint24 p q) (f g : ℝ[X]) :
    rho24 f g ≤ max (dist (coefficients f) (coefficients p))
        (dist (coefficients g) (coefficients q)) := by
  have he := Metric.infDist_le_dist_of_mem (x := (coefficients f,coefficients g))
    (show (coefficients p,coefficients q) ∈ jointImage from ⟨p,q,h,rfl⟩)
  rw [Prod.dist_eq] at he
  exact he

theorem rho24_fixed (f g : ℝ[X]) (h : Program initial 6 V) :
    rho24 f g ≤ fixedCost V f g := by
  by_contra! he
  obtain ⟨x,hx,hd⟩ := (Metric.infDist_lt_iff (fixed_nonempty V)).mp (max_lt_iff.mp he).1
  obtain ⟨y,hy,he'⟩ := (Metric.infDist_lt_iff (fixed_nonempty V)).mp (max_lt_iff.mp he).2
  obtain ⟨p,hp,dp,rfl⟩ := fixed_mem.mp hx
  obtain ⟨q,hq,dq,rfl⟩ := fixed_mem.mp hy
  have hj : Joint24 p q := ⟨dp,dq,V,h,hp,hq⟩
  exact (hj.bounds f g).not_gt (max_lt hd he')

theorem rho24_eq (f g : ℝ[X]) :
    rho24 f g = sInf {r : ℝ | ∃ V, Program initial 6 V ∧ fixedCost V f g = r} := by
  let S := {r : ℝ | ∃ V, Program initial 6 V ∧ fixedCost V f g = r}
  have hs : S.Nonempty := by
    obtain ⟨_,_,_,⟨_,_,V,hV,_⟩,_⟩ := joint_nonempty
    exact ⟨_,V,hV,rfl⟩
  have hb : ∀ r ∈ S, rho24 f g ≤ r := by
    rintro _ ⟨V,hV,rfl⟩
    exact rho24_fixed f g hV
  refine le_antisymm (le_csInf hs hb) ((Metric.le_infDist joint_nonempty).mpr ?_)
  rintro _ ⟨p,q,⟨dp,dq,V,hV,hp,hq⟩,rfl⟩
  rw [Prod.dist_eq]
  exact (csInf_le (show BddBelow S from ⟨_,hb⟩) (show fixedCost V f g ∈ S from
    ⟨V,hV,rfl⟩)).trans (max_le_max
      (Metric.infDist_le_dist_of_mem (fixed_mem.mpr ⟨p,hp,dp,rfl⟩))
      (Metric.infDist_le_dist_of_mem (fixed_mem.mpr ⟨q,hq,dq,rfl⟩)))

end
end StructureCompetition.PencilSelection
