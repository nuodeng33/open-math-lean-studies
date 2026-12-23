module

public import StructureCompetition.BinaryForms.ProjectionFactors

/-! A single well-placed projection gives a uniform exponential lower bound. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

theorem projection_lower {d : ℕ} {J : List ℝ} {s t : ℝ} (hm : 280*J.length<d)
    (ht : |s-t|≤8/100) (hp : (1/100:ℝ)^J.length≤|sineList s J|) :
    exp (-54*d/1000) ≤
    paired (shiftList (meshWidth d) J) (fun z => |coordAt s z|^d) (cis t) := by
  have hd : 0<d := by omega
  let V := shiftList (meshWidth d) J
  have hv (v) (h : v∈V.map (coordAt s)) : |v|≤meshWidth d := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact (coordAt_bound _ _).trans (shift_norm (mesh_pos hd) J u hu)
  have hn : (V.map (coordAt s)).length=J.length := by rw [List.length_map,shift_length]
  obtain ⟨y,hy,he⟩ := paired_power (d := d) (by rw [hn];omega) hv (coordAt s (cis t))
  rw [hn,coordAt_cis] at hy
  change _≤paired V (fun z => absPower d (coordAt s z)) (cis t)
  rw [paired_projection,he,hn,projection_factors,mul_pow,←pow_mul,←mul_assoc,
    mul_comm J.length 2]
  refine (projection_log hm).trans ?_
  rw [show (1/400:ℝ)=1/4*(1/100) by norm_num,mul_pow (1/4:ℝ)]
  refine mul_le_mul ?_ (residual_power d J.length ht (hy.trans (displacement hm)))
    (by positivity) (by have := mesh_pos hd;positivity)
  refine mul_le_mul (factorial_mesh hm) ?_ (by positivity) (by have := mesh_pos hd;positivity)
  have hi := pow_le_pow_left₀ (by positivity) hp 2
  rw [←pow_mul,mul_comm J.length 2,sq_abs] at hi
  exact hi

end
end StructureCompetition.BinaryForms
