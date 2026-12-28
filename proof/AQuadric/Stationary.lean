module

public import AQuadric.GradientRows

/-! A-QUADRIC-INFINITY. Tangential stationarity and the uniquely determined fourth unknown. -/
@[expose] public section
namespace MultiplicationBudget.AQuadric
noncomputable section

namespace Input

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (d : Input 𝕜) {u w l : 𝕜}

def tangent (u w l U W L : 𝕜) := 2*w*U+2*u*W+d.normal l*L
def flow (u w l U W L : 𝕜) := d.du u w l*U+d.dw u w l*W+d.dl u w l*L
def stationary (u w l : 𝕜) := d.constraint u w l = 0 ∧
  ∀ U W L : 𝕜, d.tangent u w l U W L = 0 → d.flow u w l U W L = 0

omit [CharZero 𝕜] in
lemma normal_square (l : 𝕜) : d.normal l^2 = d.disc + 4*d.T*d.conic l := by
  unfold normal disc conic
  ring

lemma transverse (hd : d.disc ≠ 0) (h : d.constraint u w l = 0) :
    ∃ A B C : 𝕜, 2*A*B=d.T*C^2 ∧ d.tangent u w l A B C ≠ 0 := by
  by_cases hw : w = 0
  · by_cases hu : u = 0
    · have hz : d.conic l = 0 := by simpa [constraint,hu] using h
      have hn : d.normal l ≠ 0 := by
        intro he
        have hm := d.normal_square l
        rw [he,hz,mul_zero,add_zero,zero_pow (by decide : 2 ≠ 0)] at hm
        exact hd hm.symm
      exact ⟨1,d.T/2,1,by ring,by simpa [tangent,hu,hw] using hn⟩
    exact ⟨0,1,0,by simp,by simp [tangent,hu]⟩
  exact ⟨1,0,0,by simp,by simp [tangent,hw]⟩

omit [CharZero 𝕜] in
lemma multiplier_iff (g : 𝕜) :
    (d.Gu ⟨u,w,l,g⟩ = 0 ∧ d.Gw ⟨u,w,l,g⟩ = 0 ∧ d.Gl ⟨u,w,l,g⟩ = 0) ↔
    ∀ U W L, d.flow u w l U W L + g*d.tangent u w l U W L = 0 := by
  simp only [Gu,Gw,Gl,flow,tangent]
  constructor
  · rintro ⟨hu,hw,hl⟩ U W L
    linear_combination U*hu+W*hw+L*hl
  intro h
  exact ⟨by linear_combination h 1 0 0, by linear_combination h 0 1 0,
    by linear_combination h 0 0 1⟩

theorem stationary_iff (hκ : d.κ ≠ 0) (hd : d.disc ≠ 0) :
    d.stationary u w l ↔ ∃! g, d.High ⟨u,w,l,g⟩ := by
  constructor
  · rintro ⟨hc,h⟩
    obtain ⟨A,B,C,_,hn⟩ := d.transverse hd hc
    let r := d.tangent u w l A B C
    let s := d.flow u w l A B C
    refine ⟨-s/r, (d.high_iff _ hκ).mpr ⟨hc,(d.multiplier_iff _).mpr ?_⟩,?_⟩
    · intro U W L
      let y := d.tangent u w l U W L
      have ht : d.tangent u w l (r*U-y*A) (r*W-y*B) (r*L-y*C) = 0 := by
        unfold y r tangent
        ring
      have he := h _ _ _ ht
      apply (mul_right_inj' hn).mp
      change r*(_ + _ * y) = r*0
      rw [mul_add,←mul_assoc,mul_div_cancel₀ _ hn]
      unfold flow at he
      unfold y s flow
      linear_combination he
    intro g hg
    have he := (d.multiplier_iff g).mp ((d.high_iff _ hκ).mp hg).2 A B C
    exact (eq_div_iff hn).mpr (by linear_combination he)
  rintro ⟨g,hg,_⟩
  obtain ⟨hc,h⟩ := (d.high_iff _ hκ).mp hg
  refine ⟨hc,fun U W L ht => ?_⟩
  simpa only [ht,mul_zero,add_zero] using (d.multiplier_iff g).mp h U W L

end Input

end
end MultiplicationBudget.AQuadric
