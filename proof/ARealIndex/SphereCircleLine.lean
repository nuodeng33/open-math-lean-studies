module

public import ARealIndex.SphereBoundary

@[expose] public section
namespace MultiplicationBudget.ARealIndex.Sphere
noncomputable section

def chordPoint (a b c e : ℝ) : ℝ × ℝ :=
  let D := b^2+c^2
  let k := Real.sqrt (D-a^2)
  ((-a*b-c*e*k)/D,(-a*c+b*e*k)/D)

theorem chord_norm_pos (a b c : ℝ) (h : a^2<b^2+c^2) : 0<b^2+c^2 := by
  nlinarith [sq_nonneg a]

theorem chord_sqrt_pos (a b c : ℝ) (h : a^2<b^2+c^2) :
    0<Real.sqrt (b^2+c^2-a^2) :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

theorem chordPoint_spec (a b c e : ℝ) (h : a^2<b^2+c^2) (he : e^2=1) :
    (chordPoint a b c e).1^2+(chordPoint a b c e).2^2=1 ∧
    a+b*(chordPoint a b c e).1+c*(chordPoint a b c e).2=0 := by
  have hD := chord_norm_pos a b c h
  have hk : (Real.sqrt (b^2+c^2-a^2))^2=b^2+c^2-a^2 :=
    Real.sq_sqrt (sub_nonneg.mpr h.le)
  unfold chordPoint
  dsimp only
  constructor
  · field_simp [hD.ne']
    have h1 := congrArg (fun x : ℝ => x*(Real.sqrt (b^2+c^2-a^2))^2*(b^2+c^2)) he
    have h2 := congrArg (fun x : ℝ => x*(b^2+c^2)) hk
    nlinarith only [h1,h2]
  · field_simp [hD.ne']
    ring

theorem chord_slope_sq (a b c : ℝ) (v : ℝ × ℝ)
    (hn : v.1^2+v.2^2=1) (hl : a+b*v.1+c*v.2=0) :
    (-b*v.2+c*v.1)^2=b^2+c^2-a^2 := by
  have hlin : b*v.1+c*v.2 = -a := by linarith
  have hlin2 := congrArg (fun x : ℝ => x^2) hlin
  have hn2 := congrArg (fun x : ℝ => (b^2+c^2)*x) hn
  nlinarith only [hlin2,hn2]

theorem chord_slope_ne (a b c : ℝ) (h : a^2<b^2+c^2) (v : ℝ × ℝ)
    (hn : v.1^2+v.2^2=1) (hl : a+b*v.1+c*v.2=0) :
    -b*v.2+c*v.1≠0 := by
  intro hz
  have H := chord_slope_sq a b c v hn hl
  rw [hz] at H
  nlinarith

theorem chord_complete (a b c : ℝ) (h : a^2<b^2+c^2) (v : ℝ × ℝ)
    (hn : v.1^2+v.2^2=1) (hl : a+b*v.1+c*v.2=0) :
    v=chordPoint a b c 1 ∨ v=chordPoint a b c (-1) := by
  let k := Real.sqrt (b^2+c^2-a^2)
  have hk : k^2=b^2+c^2-a^2 := Real.sq_sqrt (sub_nonneg.mpr h.le)
  have hs : (-b*v.2+c*v.1)^2=k^2 := (chord_slope_sq a b c v hn hl).trans hk.symm
  have hfact : (-b*v.2+c*v.1-k)*(-b*v.2+c*v.1+k)=0 := by nlinarith only [hs]
  have hD := chord_norm_pos a b c h
  rcases mul_eq_zero.mp hfact with h1|h2
  · right
    apply Prod.ext <;> unfold chordPoint <;> dsimp only
    all_goals field_simp [hD.ne']
    · dsimp [k] at h1
      linear_combination b*hl+c*h1
    · dsimp [k] at h1
      linear_combination c*hl-b*h1
  · left
    apply Prod.ext <;> unfold chordPoint <;> dsimp only
    all_goals field_simp [hD.ne']
    · dsimp [k] at h2
      linear_combination b*hl+c*h2
    · dsimp [k] at h2
      linear_combination c*hl-b*h2

theorem chord_distinct (a b c : ℝ) (h : a^2<b^2+c^2) :
    chordPoint a b c 1≠chordPoint a b c (-1) := by
  intro he
  have hD := chord_norm_pos a b c h
  have hk := chord_sqrt_pos a b c h
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  unfold chordPoint at hf hg
  dsimp only at hf hg
  field_simp [hD.ne'] at hf hg
  have hc : c=0 := by nlinarith only [hf,hk]
  have hb : b=0 := by nlinarith only [hg,hk]
  rw [hc,hb] at hD
  norm_num at hD

end
end MultiplicationBudget.ARealIndex.Sphere
