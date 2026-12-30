import KSFullOuterSlots

namespace KSOuter
open KSSeed Finset
open scoped Matrix
noncomputable section

variable {I B : Type*} [Fintype B]
  {F : I → Slot B} {i : I} (h : Splits F i)

namespace Splits

def atPoint (z : Ambient B) (y : Pair) :=
  z+h.lift ((h.n:ℂ)⁻¹ • (y-(F i).value z))

theorem atBase (z : Ambient B) : h.atPoint z ((F i).value z) = z := by
  simp [atPoint]

theorem atSelected (z : Ambient B) (y : Pair) : (F i).value (h.atPoint z y) = y := by
  have t : (h.n:ℂ) ≠ 0 := by exact_mod_cast h.hn.ne'
  rw [Slot.value,atPoint,map_add,h.selected,smul_inv_smul₀ t,Slot.value]
  abel

theorem atTranslated (z : Ambient B) (a : Period) (k : ℕ) (y : Pair) :
    h.atPoint z (y+displacement ((h.n*k) • a)) = h.atPoint z y + embed (k • h.latticeLift a) := by
  have t : (h.n:ℂ) ≠ 0 := by exact_mod_cast h.hn.ne'
  rw [atPoint,atPoint,KSDegree.repeatPeriod,Nat.cast_mul,add_sub_right_comm,
    smul_add,mul_smul,inv_smul_smul₀ t,map_add,map_smul h.lift (k:ℂ),h.commutes,embedNat,add_assoc]

theorem selectedLattice (a : Period) (k : ℕ) :
    (F i).row (k • h.latticeLift a) = (h.n*k) • a := by
  have u : (F i).row (h.latticeLift a) = h.n • a := by
    apply displacementInjective
    rw [←(F i).commutes,←h.commutes,h.selected,KSDegree.repeatPeriod]
  rw [map_nsmul,u,←mul_smul,mul_comm]

theorem still (j : I) (hj : j ≠ i) (a : Period) (k : ℕ) :
    (F j).row (k • h.latticeLift a) = 0 := by
  apply displacementInjective
  rw [←(F j).commutes,embedNat,←h.commutes,map_smul,h.other j hj,smul_zero]
  simp [displacement]
  rfl

theorem onBlock (z : Ambient B) (y : Pair) (a : Period) (k : ℕ) :
    (F i).transport (k • h.latticeLift a) (h.atPoint z y) =
      block (F i).seed (F i).dual ((h.n*k) • a) y := by
  rw [Slot.transport,h.atSelected,h.selectedLattice]

theorem regularPoint (z : Ambient B) : Differentiable ℂ (h.atPoint z) :=
  by unfold atPoint;fun_prop

end Splits

variable [Fintype I] [DecidableEq I]

structure Commutes (F : I → Slot B) (k : ℕ) (G : Ambient B → Tensor I) : Prop where
  entire : ∀ u v, Differentiable ℂ (fun z => G z u v)
  law : ∀ a z, G (z+embed (k • a))*transition F (k • a) z = transition F (k • a) z * G z

variable {k : ℕ} {G : Ambient B → Tensor I} (p : Commutes F k G)
include h p

theorem slice (hk : 0<k) (z : Ambient B) (x y : Bits I) :
    ∃ c : ℂ, part (G z) i x y = c • (1:R2) := by
  let g := fun v => part (G (h.atPoint z v)) i x y
  have s (u v : Fin 2) : Differentiable ℂ (fun t => g t u v) :=
    (p.entire _ _).comp (h.regularPoint z)
  have t (a : Period) (v : Pair) :
      g (v+displacement ((h.n*k) • a))*block (F i).seed (F i).dual ((h.n*k) • a) v =
      block (F i).seed (F i).dual ((h.n*k) • a) v*g v := by
    let A := fun j => (F j).transport (k • h.latticeLift a) (h.atPoint z v)
    have r (j) (hj : j ≠ i) : A j = 1 := (F j).idle _ (h.still j hj a k) _
    have m := congrArg (fun B => part B i x y) (p.law (h.latticeLift a) (h.atPoint z v))
    change part (G _*tensor A) i x y = part (tensor A*G _) i x y at m
    rw [rightPart A i r,leftPart A i r,show A i = _ from h.onBlock z v a k] at m
    dsimp only [g]
    rw [h.atTranslated]
    exact m
  obtain ⟨c,hc⟩ := finiteSimple _ _ (Nat.mul_pos h.hn hk) g s t
  exact ⟨c,by simpa only [g,h.atBase] using hc ((F i).value z)⟩

end
end KSOuter