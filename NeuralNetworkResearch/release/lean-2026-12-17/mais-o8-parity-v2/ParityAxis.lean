import ParityFirstMap

/-! A nonsingular chart for taking both small-parameter limits. Put
    α=√η, d=|a|/α and b=α⁴. Thus αu=sV+bdT(w). The extended maps
    below can be studied at b=d=0 without dividing by the readout. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Plane Finset Real Filter
open scoped Topology

def T (w : W) : Hidden := (eps/24) • (((w.1-5/12*w.2)/255,w.1,w.2):Hidden)
def longitudinal (v : Hidden) : ℝ := dot V v / size V
def lateral (v : Hidden) : W := (24/eps) • (v - ray (longitudinal v)).2
def axis (b d s : ℝ) (w : W) := ray s + (b*d) • T w
def state (σ α d s : ℝ) (w : W) : State := fun _ => (σ*α*d,α⁻¹ • axis (α^4) d s w)

theorem tangent (w : W) : dot V (T w) = 0 := by
  norm_num [V,T,dot,Prod.smul_mk]
  <;> ring

theorem longitudinal_axis (b d s : ℝ) (w : W) : longitudinal (axis b d s w) = s := by
  norm_num [longitudinal,axis,ray,V,T,dot,size,Prod.smul_mk]
  <;> ring

theorem split_hidden (v : Hidden) : ray (longitudinal v) + T (lateral v) = v := by
  ext <;> norm_num [lateral,longitudinal,ray,V,T,dot,size,eps,Prod.smul_mk] <;> ring

theorem linear_T (w v : W) (k : ℝ) : T (w+k • v) = T w + k • T v := by
  ext <;> simp [T] <;> ring

theorem T_ratio (w : W) (k : ℝ) : T (k • w) = k • T w := by
  ext <;> simp [T] <;> ring

theorem axis_update (σ b d s : ℝ) (w : W) (v : Hidden) {q : ℝ} (hq : q ≠ 0) :
    axis b (d*q) (s+b*d*σ*longitudinal v) (q⁻¹ • (w+σ • lateral v)) =
      axis b d s w + (b*d*σ) • v := by
  rw [axis,axis,T_ratio,linear_T]
  have h : (b*(d*q)) • (q⁻¹ • (T w+σ • T (lateral v))) =
      (b*d) • (T w+σ • T (lateral v)) := by
    rw [smul_smul,←mul_assoc,mul_assoc (b*d),mul_inv_cancel₀ hq,mul_one]
  rw [h,ray,add_smul,mul_smul (b*d*σ),smul_add,←mul_smul (b*d) σ]
  rw [show (b*d*σ) • v = (b*d*σ) • (ray (longitudinal v)+T (lateral v)) by
    rw [split_hidden]]
  unfold ray
  rw [smul_add]
  abel

theorem scaled_gate (α : ℝ) (v : Hidden) (X : Point) :
    gate (α • v) X = α*gate v X := by simp [gate];ring

theorem axis_step (b d s : ℝ) (w : W) (i : Site) :
    g (axis b d s w) i = g (ray s) i + b*d*g (T w) i := by
  simp [axis,g,gate];ring

theorem actual_gate (σ α d s : ℝ) (w : W) (i : Site) :
    g (u (state σ α d s w)) i = α⁻¹ * g (axis (α^4) d s w) i :=
  scaled_gate _ _ _

theorem height_tie {i : Site} (hi : H i = 0) (w : W) :
    g (T w) i = eps/(24*3060*1000000)*lin (Length827Trap.cut (c i/12)) w := by
  obtain ⟨hc,hp,hj,_⟩ := tie_index hi
  have hc' : c i = 12*(c i/12) := by omega
  have hp' : p i = 255+5*(c i/12) := by omega
  simp only [g,T,gate,x,Prod.smul_snd,Prod.smul_fst,smul_eq_mul,hp',lin,Length827Trap.cut]
  rw [show (c i:ℝ)=12*((c i/12:ℕ):ℝ) by exact_mod_cast hc']
  generalize c i/12=j
  push_cast
  ring

end MAIS.CoinLine.Parity.Original
