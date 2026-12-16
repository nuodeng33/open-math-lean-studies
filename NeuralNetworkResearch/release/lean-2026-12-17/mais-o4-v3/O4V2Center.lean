import O4V2Expansion
import O4V2Scalar
import O4V2CertEntry
/-! # Closure of the small box, including the exact equality ray -/
open Set
namespace MAIS.O4.V2.Center
noncomputable section
open Slice Cert.Tree

private theorem auxBounds {a c : ℝ} (ha : Axis a) (hc : Axis c) :
    S a c ≤ 1/10000 ∧ (a+c)^2 ≤ 2*S a c ∧ |a+c| ≤ 1/80 := by
  have small {x : ℝ} (hx : Axis x) : x^2 ≤ (1/160)^2 := by
    rw [sq_le_sq,abs_of_pos (show (0:ℝ) < 1/160 by norm_num)]
    exact abs_le.mpr hx
  unfold S
  refine ⟨?_,?_,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [small ha,small hc]
  · linarith only [sq_nonneg (a-c)]
  · linarith only [ha.1,hc.1]
  · linarith only [ha.2,hc.2]

private theorem diff {p w : ℝ} (hw : Bias w) (hp : Scale p) :
    |dC w - p*dH w| ≤ 1/500 := by
  obtain ⟨h1,h2,h3,h4⟩ := deriv_box hw
  have hp0 : 0 ≤ p := by linarith only [hp.1]
  rw [abs_le]
  constructor <;> linarith only [h3,h4,hp.1,hp.2,
    mul_le_mul_of_nonneg_left h1 hp0,mul_le_mul_of_nonneg_left h2 hp0]

def HH (b w u s : ℝ) := Pencil.H b + deriv Pencil.H b * (w-b) +
    16/25*(w-b)^2 + dH w * u + s/100
def CC (b w u s : ℝ) := Pencil.C b + deriv Pencil.C b * (w-b) +
    1/50*(w-b)^2 + dC w * u + 3/500*s
def TT (b u s : ℝ) := A b + 2*κ0 b*u + 1/80*s

theorem tight {a c w b : ℝ} (ha : Axis a) (hc : Axis c)
    (hw : Bias w) (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0) :
    HH b w (a+c) (S a c) ≤ sqScore (-(1/2+a)) (-(1/2+c)) w ∧
    0 ≤ crossScore (-(1/2+a)) (-(1/2+c)) w ∧
    crossScore (-(1/2+a)) (-(1/2+c)) w ≤ CC b w (a+c) (S a c) ∧
    TT b (a+c) (S a c) ≤ Tgt (A b) (κ0 b) (-(1/2+a)) (-(1/2+c)) := by
  have hb' : Bias b := by
    obtain ⟨lo,hi⟩ := Pencil.narrow hb hn
    constructor <;> linarith only [lo,hi]
  have hP := tangents hw hb'
  obtain ⟨hh,hl,hu⟩ := rem_bounds ha hc hw
  obtain ⟨_,_,hadd⟩ := auxBounds ha hc
  have hzero : 1/20 ≤ Pencil.C w := by
    have hn0 : 0 ≤ w := by linarith only [hw.1]
    unfold Pencil.C
    linarith only [pow_le_pow_left₀ hn0 hw.2 3,pow_nonneg hn0 5,pow_nonneg hn0 4,
      sq_nonneg w,hn0]
  have hg : |dC w*(a+c)| ≤ (131/10000)*(1/80) := by
    rw [abs_mul]
    have hd : |dC w| ≤ 131/10000 := abs_le.mpr ⟨(deriv_box hw).2.2.1,
      by linarith only [(deriv_box hw).2.2.2]⟩
    exact mul_le_mul hd hadd (abs_nonneg _) (by norm_num)
  rw [expansionH ha hc hw,expansionC ha hc hw]
  unfold HH CC TT Tgt
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [hh,hP.1]
  · linarith only [hl,hzero,(abs_le.mp hg).1]
  · linarith only [hu,hP.2]
  · have hk := (coeff_bounds hb hn).2.2
    have hx := mul_le_mul_of_nonpos_left (add_le_add (pot_up ha) (pot_up hc))
      (show κ0 b ≤ 0 by linarith only [hk])
    have hq := mul_le_mul_of_nonneg_right hk (sn a c)
    unfold S at *
    linarith only [hx,hq,sq_nonneg a,sq_nonneg c]

theorem compare {a c w b : ℝ} (ha : Axis a) (hc : Axis c)
    (hw : Bias w) (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0) :
    crossScore (-(1/2+a)) (-(1/2+c)) w ^ 2 ≤
      Tgt (A b) (κ0 b) (-(1/2+a)) (-(1/2+c)) * sqScore (-(1/2+a)) (-(1/2+c)) w := by
  have hb' : Bias b := by
    obtain ⟨lo,hi⟩ := Pencil.narrow hb hn
    constructor <;> linarith only [lo,hi]
  obtain ⟨hl,c0,cu,tl⟩ := tight ha hc hw hb hn
  obtain ⟨hs,hh,hu⟩ := auxBounds ha hc
  have hd : |w-b| ≤ 1/125 := by
    obtain ⟨lo,hi⟩ := Pencil.narrow hb hn
    rw [abs_le]; constructor <;> linarith only [lo,hi,hw.1,hw.2]
  obtain ⟨⟨lo,hi⟩,hlo,hhi⟩ := Pencil.bracket hb hn
  have hpH : 0 < Pencil.H b := by linarith only [hlo]
  let p := Pencil.C b / Pencil.H b
  have hp : Scale p := ⟨(le_div_iff₀ hpH).mpr (by linarith only [lo,hhi]),
    (div_le_iff₀ hpH).mpr (by linarith only [hi,hlo])⟩
  have hV := value_box hb'
  have hq : |deriv Pencil.H b * (w-b)| ≤ 1/4 * (1/125) := by
    rw [abs_mul,abs_of_nonneg hV.1]
    exact mul_le_mul hV.2.1 hd (abs_nonneg _) (by norm_num)
  have hj : |dH w * (a+c)| ≤ 134/10000 * (1/80) := by
    rw [abs_mul]
    have hww : |dH w| ≤ 134/10000 := abs_le.mpr ⟨(deriv_box hw).1,
      by linarith only [(deriv_box hw).2.1]⟩
    exact mul_le_mul hww hu (abs_nonneg _) (by norm_num)
  have hhp : 3/50 ≤ HH b w (a+c) (S a c) := by
    unfold HH
    linarith only [hlo,(abs_le.mp hq).1,(abs_le.mp hj).1,sq_nonneg (w-b),sn a c]
  have he : 2*deriv Pencil.C b = p * deriv Pencil.H b := by
    unfold p
    rw [div_mul_eq_mul_div,eq_div_iff hpH.ne']
    linarith only [Pencil.stationary b,hn]
  have h0 : p * Pencil.H b = Pencil.C b := div_mul_cancel₀ _ hpH.ne'
  have ha0 : A b = p * Pencil.C b := by unfold A p; field_simp <;> ring
  have hk : 2 * κ0 b = 2*p*dC b - p^2*dH b := by unfold κ0 p;ring
  have hstar : CC b w (a+c) (S a c)^2 ≤ TT b (a+c) (S a c) * HH b w (a+c) (S a c) := by
    apply recover (p:=p) (r:=a+c) (d:=w-b) (sn a c) hs hh hhp
    · have h := strong hp hh (sn a c) (secants hw hb' hp)
      refine h.trans_eq ?_
      unfold TT HH CC
      rw [ha0,hk]
      linear_combination -p * h0 + p * (w-b) * he
    · have h := error (u:=a+c) hp (sn a c) hd ⟨hV.1,hV.2.1⟩ (diff hw hp)
      refine le_trans (le_of_eq (congrArg (fun v : ℝ => |v|) ?_)) h
      unfold CC HH
      linear_combination -h0 + (w-b)/2 * he
  have ht : 0 ≤ TT b (a+c) (S a c) := by
    apply le_of_mul_le_mul_right _ (show 0 < HH b w (a+c) (S a c) by linarith only [hhp])
    rw [zero_mul]
    exact (sq_nonneg _).trans hstar
  exact (pow_le_pow_left₀ c0 cu 2).trans (hstar.trans (mul_le_mul tl hl
    (by linarith only [hhp]) (ht.trans tl)))

theorem center_claim {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0) :
    CenterClaim b := by
  intro y z w hy hz hw
  have h := compare (a:=y-1/2) (c:=z-1/2)
    ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    ⟨by linarith only [hz.1],by linarith only [hz.2]⟩ ⟨hw.1,hw.2⟩ hb hn
  rwa [show (1:ℝ)/2+(y-1/2)=y by ring,show (1:ℝ)/2+(z-1/2)=z by ring] at h

theorem global_value {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0) :
    O4FirstCap.frontier 3 2 (3/4) (1/2) = 1/4 - 3 * Pencil.C b ^ 2 / Pencil.H b :=
  frontier_of_interior hb hn (toInterior hb hn (center_claim hb hn))

theorem physical_value :
    ∃ b : ℝ, b ∈ Icc (0:ℝ) (1/2) ∧ Pencil.N b = 0 ∧
      O4FirstCap.frontier 3 2 (3/4) (1/2) = 1/4 - 3 * Pencil.C b ^ 2 / Pencil.H b := by
  obtain ⟨b,hl,hu,hn⟩ := Pencil.center
  have hb : b ∈ Icc (0:ℝ) (1/2) := ⟨by linarith only [hl],by linarith only [hu]⟩
  exact ⟨b,hb,hn,global_value hb hn⟩

#print axioms physical_value
#print axioms tight
#print axioms compare
end
end MAIS.O4.V2.Center

