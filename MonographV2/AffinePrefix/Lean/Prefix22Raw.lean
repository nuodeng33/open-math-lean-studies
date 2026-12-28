import Prefix22Compact
noncomputable section
namespace MF25.Prefix22
def hh (p : Pt) (z t : ℝ) (i : ℕ) := t*R p i + W p (i-1)+(2*z-W p 10)*W p i
structure Raw (p : Pt) where
  z : ℝ
  t : ℝ
  y : ℝ
  l : ℝ
  b : ℝ
  c : ℝ
  pos : 0<t
  mid : l=u p*y+v p*z+w p
  ten : 2*y = 2*Y0 p z+t*R p 10
  nine : t*L1 p z=P3 p z
  eight : 2*b=hh p z t 8-y^2-2*z*l
  seven : 2*c=hh p z t 7-2*z*b-2*y*l
  low : (hh p z t 3-2*b*c)-u p*(hh p z t 4-b^2-2*l*c)-
    v p*(hh p z t 5-2*y*c-2*b*l)-w p*(hh p z t 6-2*z*c-2*b*y-l^2)=0

theorem Raw.compact {p : Pt} (d : Raw p) : ∃ T∈Set.Icc (0:ℝ) 1, bad p d.z T := by
  let k := (1+d.t)⁻¹
  have kp : 0<k := by dsimp [k];have := d.pos; positivity
  have kt : k*(1+d.t)=1 := inv_mul_cancel₀ (by linarith [d.pos])
  let T := k*d.t
  have s : 1-T=k := by unfold T;linarith
  have hY : yn p d.z T=k*d.y := by rw [yn,s];unfold T;linear_combination -k/2*d.ten
  have hL : ln p d.z T=k*d.l := by rw [ln,hY,s,d.mid];ring
  have hH (i : ℕ) : hn p d.z T i=k*hh p d.z d.t i := by rw [hn,s,hh];unfold T;ring
  have hB : bn p d.z T=k^2*d.b := by rw [bn,hH,hY,hL,s];linear_combination -k^2/2*d.eight
  have hC : cn p d.z T=k^2*d.c := by rw [cn,hH,hY,hL,hB,s];linear_combination -k^2/2*d.seven
  have psg : 0≤P3 p d.z*L1 p d.z := by rw [←d.nine];nlinarith [mul_nonneg d.pos.le (sq_nonneg (L1 p d.z))]
  refine ⟨T,⟨mul_nonneg kp.le d.pos.le,by linarith⟩,psg,?_,?_⟩
  · rw [s,←d.nine];unfold T;ring
  · rw [F,s,hB,hC,hL,hY];simp only [hH]
    linear_combination k^4*d.low

end MF25.Prefix22
