module
public import StructureCompetition.Physical45.FivePosition
public import StructureCompetition.Marks45.Ordered
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Marks45
noncomputable section
def canonical (v : ℝ) : Thirteen :=
 let z := arm2 v
 let x := ix0 v
 let m := ix3 v z
 let t := ix4 v z
 ![x,ix1 v z,z,m,t,ix5 v z,ix6 v z,ix7 v z,ix8 v z,markTarget v 1,
   markTarget v 0,markTarget v 12,markTarget v 24-x*m^2-m*t/2-v*t^2/4]
private theorem normalized_unique {v : ℝ} {d : Thirteen}
 (hx : d 0=ix0 v) (hm : ∀ n∈lowerIndices, matchLower d v n) : d=canonical v := by
 obtain ⟨_hp,h2⟩ := required_mark hx hm
 obtain ⟨h1,h7,h8,h3,h4,h5,h6⟩ := readNormalized hx hm
 rw [h2] at h1 h7 h8 h3 h4 h5 h6
 have hi : d 9=markTarget v 1 := by simpa only [matchLower,arm_1] using hm 1 (by decide)
 have hj : d 10=markTarget v 0 := by simpa only [matchLower,arm_0] using hm 0 (by decide)
 have hl : d 11=markTarget v 12 := by simpa only [matchLower,arm_12] using hm 12 (by decide)
 have hr := hm 24 (by decide)
 unfold matchLower at hr
 rw [arm_24,hx,h3,h4] at hr
 funext i
 fin_cases i
 · exact hx
 · exact h1
 · exact h2
 · exact h3
 · exact h4
 · exact h5
 · exact h6
 · exact h7
 · exact h8
 · exact hi
 · exact hj
 · exact hl
 · change d 12=markTarget v 24-ix0 v*(ix3 v (arm2 v))^2-ix3 v (arm2 v)*ix4 v (arm2 v)/2-v*(ix4 v (arm2 v))^2/4
   linarith [hr]
theorem Incidence.five_mark {z : Marks45.Chart} (h : Incidence z fiveTarget) {v : ℝ} (hv : root z v) :
 interpolate z v = scaled (z.1 0) (canonical v) := by
 obtain ⟨hx,hm⟩ := h.five_lower hv
 have e : (unscaled (z.1 0) (interpolate z v)) 0=ix0 v := by rw [hx];dsimp [ix0];ring
 have hh := normalized_unique (d:=unscaled (z.1 0) (interpolate z v)) e hm
 rw [←hh,scale_eq h.nonzero]
/-- A chart in the original full physical fiber is identified by its two root
positions alone, with no boundedness assumption on the other 37 slots. -/
theorem Incidence.five_identified {z q : Marks45.Chart}
 (hz : Incidence z fiveTarget) (hq : Incidence q fiveTarget)
 (ha : minus z=minus q) (hb : plus z=plus q) : z=q := by
 have eq := hz.unique_shared hq
 have xm := hz.five_mark ((position_roots hz.roots.le).mpr (Or.inr rfl))
 have xp := hz.five_mark ((position_roots hz.roots.le).mpr (Or.inl rfl))
 have ym := hq.five_mark ((position_roots hq.roots.le).mpr (Or.inr rfl))
 have yp := hq.five_mark ((position_roots hq.roots.le).mpr (Or.inl rfl))
 have ho : ordered z=ordered q := by
   unfold ordered
   rw [xm,xp,ym,yp,eq,ha,hb]
 exact (forget_ordered hz.roots).symm.trans ((congrArg forget ho).trans (forget_ordered hq.roots))
#print axioms Incidence.five_identified
end
end StructureCompetition.Physical45.Radial

