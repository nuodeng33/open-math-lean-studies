import KSFullSigmaAdjoint

namespace KSDegree
open Complex KSSeed
open scoped Matrix
noncomputable section

def mate (j : Bool) (n : ℕ) (hn : 0<n) (L : Line) :=
  let R := (detLine (mid j)).pull (times n hn)
  backLine (L.product (R.product R))

theorem mateDegree (j : Bool) (n : ℕ) (hn : 0<n) (L : Line) :
    2*(mate j n hn L).dx + (mate j n hn L).dy =
      4*(L.dx+L.dy)+8*(n:ℤ)^2 := by
  let R := (detLine (mid j)).pull (times n hn)
  have t := backDegrees (L.product (R.product R))
  rw [mate]
  dsimp only [R] at t
  rw [t.1,t.2]
  simp only [Line.dx,Line.dy,Line.productD,timesD]
  have a := midDegrees j
  unfold Line.dx Line.dy at a
  rw [a.1,a.2]
  ring

structure Twisted (j : Bool) (n : ℕ) (L : Line) (w : Pair → Column) : Prop where
  entire : ∀ i, Differentiable ℂ (fun z => w z i)
  relation : ∀ a z, (mid j).twist (n • a) ((n:ℂ) • z) *ᵥ w z =
    L.F a z • w (z+displacement a)

theorem backAdd (a : Period) (z : Pair) :
    back (z+displacement a) = back z+displacement (backIndices a) := by
  rw [←backPeriod]
  apply Prod.ext <;> simp [back,mul_add]

theorem convertTwist (j : Bool) (n : ℕ) (hn : 0<n) (L : Line)
    (w : Pair → Column) (h : Twisted j n L w) :
    Vector (U j (4*n) (by omega)) (mate j n hn L) (w ∘ back) := by
  refine ⟨fun i => (h.entire i).comp (by unfold back;fun_prop),?_⟩
  intro a z
  let b := n • backIndices a
  let u := (n:ℂ) • back z
  let s := (mid j).factor b u
  have k := h.relation (backIndices a) (back z)
  rw [LatticeMap.twist,Matrix.smul_mulVec,inv_pow] at k
  have k' := congrArg (fun y : Column => s^2 • y) k
  change s^2 • (s^2)⁻¹ • _ = _ at k'
  rw [smul_inv_smul₀ (pow_ne_zero 2 ((mid j).diagUnit b u))] at k'
  rw [actsBack j n hn,Function.comp_apply,Function.comp_apply,backAdd]
  change _ = (L.F (backIndices a) (back z) * (s*s)) • _
  rw [←pow_two,mul_comm,mul_smul]
  exact k'

theorem backOnto : Function.Surjective back := by
  intro x
  have a : 1-I ≠ 0 := by
    intro h
    have p := congrArg Complex.re h
    simp at p
  exact ⟨(x.1/(1-I),x.2/2),by
    simp [back,mul_div_cancel₀ _ a,mul_div_cancel₀ _ (two_ne_zero : (2:ℂ) ≠ 0)]⟩

theorem stableTwist (j : Bool) (n : ℕ) (hn : 0<n) (L : Line) (w : Pair → Column)
    (h : Twisted j n L w) (nw : ∃ z, w z ≠ 0) : L.dx+L.dy < 0 := by
  obtain ⟨z,nz⟩ := nw
  obtain ⟨x,rfl⟩ := backOnto z
  have e := stable j (4*n) (by omega) _ _ (convertTwist j n hn L w h) ⟨x,nz⟩
  rw [mateDegree] at e
  push_cast at e
  nlinarith

end
end KSDegree