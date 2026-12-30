import KSFullReframeRows

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Key Slot V Γ PairFibre FourFibre)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

def agreement (T : KSDeck.Data A) (z : V) (G : A ≃ₗ[ℂ] A) (a b : A) :=
  ∃ x y, T.nerve.cech.Cycle x ∧ T.nerve.cech.Cycle y ∧ T.nerve.cech.EqualNonzero x y ∧
    G ((x 0 KSDeck.base 3 3 : KSDeck.Sec A).val z) = a ∧
    G ((y 0 KSDeck.base 3 3 : KSDeck.Sec A).val z) = b ∧ a=b ∧ a≠0

theorem matchAt (T : KSDeck.Data A) {F H : V → A} (h : KSDeck.exhibits T F H)
    (z : V) (hz : KSDeck.plane z) (G : A ≃ₗ[ℂ] A) (a b : A)
    (p : G (F z) = a) (q : G (H z) = b) (e : F z = H z) (n : F z ≠ 0) :
    agreement T z G a b := by
  obtain ⟨x,y,u,v,w⟩ := h.2
  refine ⟨x,y,u.1,v.1,w,?_,?_,?_,?_⟩
  · rw [u.2 z hz,p]
  · rw [v.2 z hz,q]
  · rw [←p,←q,e]
  rw [←p]
  exact fun t => n (G.injective (t.trans (map_zero G).symm))

variable (L : LatticeMap)
theorem mixedLive (i j : Bool) (z : V) (h : KSDeck.plane z) :
    KSDeck.via L (KSDeck.slots (Reflection.which i j)) false i j z ≠ 0 := by
  have p := (KSDeck.reversal L).unitVia
    (KSDeck.compare (KSDeck.slots (Reflection.which i j)) 0 z) i j (KSDeck.lies _ _ h) 0
  have q : KSDeck.via L (KSDeck.slots (Reflection.which i j)) false i j z 1 ≠ 0 := by
    cases i <;> cases j <;> exact p
  exact fun e => q (by rw [e];rfl)

theorem finalLive (p : Bool) (z : V) : KSDeck.target L (KSDeck.slots 5) p false z ≠ 0 := by
  intro h
  have e := DFunLike.congr_fun h (KSLocal.outer (1:PairFibre) 1)
  rw [KSDeck.target,Reflection.targetFormula,capLeft,one_mul] at e
  norm_num [KSLocal.last,Fin.sum_univ_two] at e

end
end KSReframe