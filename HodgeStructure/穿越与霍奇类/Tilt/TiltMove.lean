import TiltSpanning

namespace TiltChoice
open Matrix Finset
noncomputable section
open PeriodMotion

variable {C : Table}

def responds (C : Table) (v : BitSpace) :=
  ∀ x y : Point, C (x+v.2) (y+v.2) = shade (pairing v.1 (x+y)) * C x y

theorem generator {p z : Point} (h : C * signed p z = signed p z * C) :
    responds C (p,z) := by
  intro x y
  have ha : (C * signed p z) x (y+z) = C x y * shade (pairing p y) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single y]
    · simp [signed_apply]
    · intro b _ hb
      rw [signed_apply,ite_eq_right (fun h => hb (add_right_cancel h.symm)),mul_zero]
    · simp
  have hb : (signed p z * C) x (y+z) = shade (pairing p x) * C (x+z) (y+z) := by
    rw [Matrix.mul_apply,Finset.sum_eq_single (x+z)]
    · simp [signed_apply]
    · intro b _ hn
      rw [signed_apply,ite_eq_right hn,zero_mul]
    · simp
  rw [h,hb] at ha
  change C (x+z) (y+z) = shade (pairing p (x+y)) * C x y
  calc
    _ = shade (pairing p x) * (shade (pairing p x) * C (x+z) (y+z)) := by
      rw [← mul_assoc,shadeSquare,one_mul]
    _ = _ := by rw [ha,addPairing,shadeAdd]; ring

theorem compose {r s : BitSpace} (hr : responds C r) (hs : responds C s) :
    responds C (r+s) := by
  intro x y
  rw [Prod.snd_add,Prod.fst_add,← add_assoc,← add_assoc,hs,hr]
  rw [show x+r.2+(y+r.2) = x+y by
       rw [add_add_add_comm,doublePoint,add_zero],
       pairingCom (r.1+s.1),addPairing (x+y) r.1 s.1,shadeAdd,
       pairingCom (x+y) r.1,pairingCom (x+y) s.1]
  ring

theorem zero_response (C : Table) : responds C 0 := by
  intro x y
  simp [shade,pairing]

theorem every (h : ∀ i, C * Γ i = Γ i * C) (v : BitSpace) : responds C v := by
  have hm : v ∈ Submodule.span (ZMod 2) (Set.range axis) := by rw [full_bits]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact generator (p := phase i.castSucc) (z := displace i.castSucc) (h _)
  | zero => exact zero_response _
  | add _ _ _ _ ha hb => exact compose ha hb
  | smul a x _ hx =>
    rcases (show ∀ t : ZMod 2, t=0 ∨ t=1 by decide) a with rfl|rfl
    · rw [zero_smul]; exact zero_response _
    · rwa [one_smul]

theorem diagonal (h : ∀ i, C * Γ i = Γ i * C) (x : Point) : C x x = C 0 0 := by
  simpa [shade,pairing] using every h (0,x) 0 0

theorem vanishes (h : ∀ i, C * Γ i = Γ i * C) {x y : Point} (hn : x ≠ y) : C x y = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hz : x i+y i ≠ 0 := by
    intro he
    apply hi
    exact add_right_cancel (he.trans (congrFun (doublePoint y) i).symm)
  have ht := every h (Pi.single i 1,0) x y
  have hg : pairing (Pi.single i 1) (x+y) = x i + y i := by
    simp [pairing,Pi.single_apply,ite_mul]
  simp [hg,shade,hz] at ht
  linarith

theorem centralizer (h : ∀ i, C * Γ i = Γ i * C) : C = C 0 0 • (1 : Table) := by
  ext x y
  by_cases hh : x=y
  · subst y
    simpa using diagonal h x
  simp [hh,vanishes h hh]

end
end TiltChoice
