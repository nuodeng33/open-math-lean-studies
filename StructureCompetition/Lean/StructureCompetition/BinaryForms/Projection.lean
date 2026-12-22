module

public import StructureCompetition.BinaryForms.OrbitCount

/-! All closest symmetric rank-one forms are the distinct orthogonal projections indexed by projective contacts. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {s t : ℝ}

def bestLines (d : ℕ) (P : ℝ[X]) := {t ∈ period | |traceForm d P t|=spectral d P}
def closest (d : ℕ) (P : ℝ[X]) := {Q | Nearest d P Q}

theorem RankOne.at_angle (h : RankOne d Q) :
    ∃ t∈period, ∃ c : ℝ, Q=c • axis d t := by
  obtain ⟨x,y,a,hxy,rfl⟩ := h
  obtain ⟨t,ht,u,_,rfl,rfl⟩ := projective_angle hxy
  refine ⟨t,ht,a*u^d,form_ext ((atom_form _ _ _).scale _) ((axis_form _ _).scale _)
    (fun x y => ?_)⟩
  rw [hom_smul,hom_smul,axis,hom_atom,hom_atom,show u*cos t*x+u*sin t*y=u*(cos t*x+sin t*y) by ring,
    mul_pow,mul_assoc]

theorem Nearest.distance (h : Nearest d P Q) :
    energy d (P-Q)=energy d P-spectral d P^2 := by
  obtain ⟨s,_,hs⟩ := spectral_contact d P
  obtain ⟨hv,he⟩ := projection_nearest d P hs
  exact le_antisymm ((h.2 _ hv.1).trans_eq he) (cone_bound _ _ h.1)

theorem nearest_iff : Nearest d P Q ↔ ∃ t∈bestLines d P, projection d P t=Q := by
  refine ⟨fun h => ?_,?_⟩
  · obtain ⟨t,ht,c,rfl⟩ := h.1.at_angle
    have he := h.distance
    rw [axis,atom_distance _ _ (cos_sq_add_sin_sq t)] at he
    change energy d P-traceForm d P t^2+(c-traceForm d P t)^2=energy d P-spectral d P^2 at he
    have hb := pow_le_pow_left₀ (abs_nonneg _) (trace_le d P t) 2
    rw [sq_abs] at hb
    have hc : c=traceForm d P t := sub_eq_zero.mp (sq_eq_zero_iff.mp
      (by linarith only [hb,he,sq_nonneg (c-traceForm d P t)]))
    refine ⟨t,⟨ht,?_⟩,by rw [hc];rfl⟩
    apply (sq_eq_sq₀ (abs_nonneg _) (spectral_nonneg _ _)).mp
    rw [sq_abs]
    rw [hc,sub_self] at he
    linarith only [he]
  rintro ⟨t,ht,rfl⟩
  exact (projection_nearest _ _ ht.2).1

theorem closest_image (d : ℕ) (P : ℝ[X]) :
    closest d P=projection d P '' bestLines d P :=
  Set.ext (fun _ => nearest_iff)

theorem projection_injective (hd : 0<d) (hp : Form d P) (hn : P≠0) :
    Set.InjOn (projection d P) (bestLines d P) := by
  intro s hs t ht he
  by_contra hne
  have hv := congrArg (fun Q => |traceForm d Q t|) he
  change |traceForm d (traceForm d P s • axis d s) t|=
    |traceForm d (traceForm d P t • axis d t) t| at hv
  rw [trace_scale,trace_scale,axis_value,axis_value,sub_self,cos_zero,one_pow,mul_one,
    abs_mul,abs_pow,hs.2,ht.2] at hv
  exact (mul_lt_of_lt_one_right (spectral_pos hp hn)
    (pow_lt_one₀ (abs_nonneg _) (distinct_cos_lt hs.1 ht.1 hne) hd.ne')).ne hv

theorem closest_card (hd : 0<d) (hp : Form d P) (hn : P≠0) :
    (closest d P).ncard=(bestLines d P).ncard := by
  rw [closest_image,(projection_injective hd hp hn).ncard_image]

theorem normalized_lines (hp : Form d P) (hn : P≠0) :
    bestLines d P=contacts d ((spectral d P)⁻¹ • P) := by
  have hs := spectral_pos hp hn
  ext t
  simp only [bestLines,contacts,Set.mem_ofPred_eq,Active,trace_scale,
    ←div_eq_inv_mul,abs_div,abs_of_pos hs,div_eq_one_iff_eq hs.ne']

end
end StructureCompetition.BinaryForms
