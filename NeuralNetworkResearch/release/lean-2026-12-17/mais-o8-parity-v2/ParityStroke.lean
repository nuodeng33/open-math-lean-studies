import ParityChamber

/-! The guard variables are linear projections of actual hidden weights;
    there is no division by the evolving readout. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Finset Filter
open scoped Topology
attribute [local irreducible] pattern live

def transverse (η : ℝ) (U : Hidden) := η⁻¹ • lateral U
def tieMask (η : ℝ) (S : State) := alphabet (actualChoice (transverse η (u S)))

variable {η : ℝ} {S : State} {m : Choice}

theorem lateral_linear (x y : Hidden) (c : ℝ) :
    lateral (x+c • y) = lateral x+c • lateral y := by
  ext <;> simp [lateral,longitudinal,dot,ray] <;> ring

theorem lateral_ray (t : ℝ) : lateral (ray t) = 0 := by
  have he := lateral_axis 0 0 t 0
  simpa [axis] using he

theorem tie_sign (he : 0 < η) {i : Site} (hi : H i = 0) (U : Hidden) :
    0 < g U i ↔ 0 < lin (Length827Trap.cut (c i/12)) (transverse η U) := by
  have hh := input.2.2.1
  have hu : g U i = g (T (lateral U)) i := by
    calc
      _ = g (axis 1 1 (longitudinal U) (lateral U)) i := by
        rw [axis,one_mul,one_smul,split_hidden]
      _ = _ := by rw [axis_step,ray_height,hi,Int.cast_zero,mul_zero,zero_add,one_mul,one_mul]
  rw [hu,height_tie hi,transverse,cut_scaled,mul_pos_iff_of_pos_left (by positivity),
    mul_pos_iff_of_pos_left (by positivity)]

theorem chamber_mask (he : 0 < η) (hc : chamber (unpack S))
    (hm : selects m (transverse η (u S))) : live L (u S) = pattern m := by
  ext i
  rw [mem_live,pattern_iff]
  rcases lt_trichotomy (H i) 0 with h|h|h
  · have hz : g (u S) i < 0 := lt_of_not_ge fun h0 =>
      (mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr h.le) h0).not_gt (hc.1 i h.ne)
    simp only [h.not_gt,h.ne,hz.not_gt,false_and,or_self]
  · obtain ⟨hl,hp,hj,_⟩ := tie_index h
    have h1 : c i = 12*(c i/12) := by omega
    have h2 : p i = 255+5*(c i/12) := by omega
    have hh : m (c i) (p i) = Length827Bridge.onTie m (c i/12) := congrArg₂ m h1 h2
    rw [tie_sign he h,hh,hm _ (by omega) (by omega),h]
    simp
  · have hz : 0 < g (u S) i := (mul_pos_iff_of_pos_left (Int.cast_pos.mpr h :
       (0:ℝ)<H i)).mp (hc.1 i h.ne')
    exact iff_of_true hz (.inl h)

theorem physical_force (hm : live L (u S) = pattern m) (η : ℝ) :
    u (update L eps η S) = u S + (η*a S) • force m 1 (a S) (u S) := by
  have he (i : Site) (hi : i ∈ pattern m) : flow S i = forceTerm 1 (a S) (u S) i := by
    have h : 0 < g (u S) i := mem_live.mp (hm.symm ▸ hi)
    have h' : f S (x i) = a S*g (u S) i := by
      simp only [f,Fin.sum_univ_one,term]
      change a S * max (g (u S) i) 0 = _
      rw [max_eq_left h.le]
    rw [flow,Mixed.residual,h',forceTerm,decay,one_mul,div_eq_mul_inv,one_div]
  change ( (u S).1 + η*a S*∑ i ∈ live L (u S),flow S i,
    (u S).2.1 + η*a S*∑ i ∈ live L (u S), flow S i*(p i:ℝ),
    (u S).2.2 + η*a S*∑ i ∈ live L (u S), flow S i*(c i:ℝ)) = _
  rw [hm,sum_congr rfl he,sum_congr rfl (fun i hi => congrArg (· * (p i:ℝ)) (he i hi)),
    sum_congr rfl (fun i hi => congrArg (· * (c i:ℝ)) (he i hi))]
  rfl

theorem stroke (he : 0 < η) (hc : chamber (unpack S)) :
    transverse η (u (update L eps η S)) =
    transverse η (u S) + a S • push (tieMask η S) (unpack S) := by
  have hm : selects (tieMask η S) (transverse η (u S)) := realized _
  rw [physical_force (chamber_mask he hc hm),transverse,lateral_linear,smul_add,
     smul_smul,inv_mul_cancel_left₀ he.ne']
  rfl

end MAIS.CoinLine.Parity.Original
