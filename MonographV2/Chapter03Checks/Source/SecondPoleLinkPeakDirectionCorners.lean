import SecondPoleLinkPeakDirectionGuard

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

inductive Corner (z : Fin 11→K) : Key→Prop where
 | te0001w : Corner z ⟨0,none,false,true,0⟩
 | te0001b : Corner z ⟨0,none,false,true,1⟩
 | te0101w : Corner z ⟨0,some 0,false,true,0⟩
 | te0300b (vc : z 6=0) (vd : z 0=0) (vt : z 3=0) : Corner z ⟨0,some 1,false,false,1⟩
 | te0310r (vc : z 6=0) (vd : z 0=0) (vf : z 2=0) (vs : z 5=0) (vt : z 3=0) : Corner z ⟨0,some 1,true,false,3⟩
 | te0401w : Corner z ⟨0,some 2,false,true,0⟩
 | te0401b (vd : z 0=0) (vf : z 2=0) (vg : z 9=0) (vr : z 10=0) (vs : z 5=0) (vx : z 1=0) : Corner z ⟨0,some 2,false,true,1⟩
 | te0411b (vd : z 0=0) (vf : z 2=0) (vg : z 9=0) (vr : z 10=0) (vs : z 5=0) (vx : z 1=0) : Corner z ⟨0,some 2,true,true,1⟩
 | te1000w (vb : z 8=7) (vd : z 0=0) (vg : z 9=0) (vr : z 10=0) (vs : z 5=0) (vt : z 3=0) (vu : z 4=0) (vx : z 1=0) : Corner z ⟨1,none,false,false,0⟩
 | te1001w (vb : z 8=7) (vd : z 0=0) (vg : z 9=0) (vr : z 10=0) (vs : z 5=0) (vt : z 3=0) (vu : z 4=0) (vx : z 1=0) : Corner z ⟨1,none,false,true,0⟩
 | te2000w (vb : z 8=9) (vc : z 6=0) (vd : z 0=0) (vg : z 9=0) (vr : z 10=0) (vt : z 3=0) (vx : z 1=0) : Corner z ⟨2,none,false,false,0⟩
 | te2010w (vb : z 8=9) (vc : z 6=0) (vd : z 0=0) (vg : z 9=0) (vr : z 10=0) (vt : z 3=0) : Corner z ⟨2,none,true,false,0⟩
 | te2310b (vc : z 6=0) (vd : z 0=0) (vg : z 9=0) (vr : z 10=0) (vt : z 3=0) : Corner z ⟨2,some 1,true,false,1⟩

/-- The main case uses the system-193 theorem through the common
statement over the eleven original packed equations. -/
def AxisExcluded : Prop := ∀ {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ→K),
      (∀ u∈TransferWide.Reduction.Case193.orig.take 11,
        TransferWide.evalSPoly 11 x (TransferWide.unpackSPoly 2502 u)=0) →
      x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0

theorem main_reject (done : AxisExcluded) {o : Fin 4}
    (h : Marked ⟨0,none,false,false,o⟩ x) : False := by
  let _ : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  have roots (i : Fin 11) : Balanced.evalTerms (polys i) x=0 := by
    have e := h.system i
    have q : face (Key.mode ⟨0,none,false,false,o⟩) i=polys i := by
      apply List.filter_eq_self.mpr
      intro t _
      rfl
    rwa [q] at e
  obtain ⟨a,b,c,r⟩ := affine done x roots
  fin_cases o
  · exact zero_ne_one (a.symm.trans (h.place 7))
  · exact zero_ne_one (b.symm.trans (h.place 8))
  · exact zero_ne_one (c.symm.trans (h.place 9))
  exact zero_ne_one (r.symm.trans (h.place 10))

#print axioms AxisExcluded
#print axioms main_reject

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
