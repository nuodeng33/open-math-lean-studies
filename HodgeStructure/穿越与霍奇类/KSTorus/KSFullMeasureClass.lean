import KSFullHaar

namespace KSTorus
open MeasureTheory KSFull KSClifford KSEnergy
noncomputable section
variable {N : Type*} [Fintype N] {n : ℕ}

theorem integralExact (f : C(T N,ℝ)) (w : (N → ℝ) → Flat N n)
    (hw : ContDiff ℝ 1 w) (hp : periodic w) (a : Fin (n+1) → N → ℤ) (c : ℝ)
    (h : ∀ x, extDeriv w x (fun i => lattice (a i)) = f (proj x) - c) :
    ∫ t, f t ∂haar N = c := by
  let v := fun i => lattice (a i)
  let p := fun i : Fin (n+1) => fun x => w x (i.removeNth v)
  have g (i) : ContDiff ℝ 1 (p i) :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ (i.removeNth v)).contDiff.comp hw
  have period (i x) : p i (x+v i) = p i x := by simp only [p,v,hp x (a i)]
  let z := fun i => direction (p i) (g i) (v i)
  have e : (∑ i, ((-1:ℝ)^i.val) • z i) = unwrap f - ContinuousMap.const _ c := by
    ext x
    have b := h x
    rw [extDeriv_apply (hw.differentiable (by decide) x)] at b
    simpa [z,p,v,direction,unwrap,zsmul_eq_mul] using b
  have u (i) : box (List.ofFn v) (((-1:ℝ)^i.val) • z i) = 0 := by
    rw [map_smul,boxKill _ (v i) _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
      (zeroAverage _ (g i) _ (period i)),smul_zero]
  have b := congrArg (box (List.ofFn v)) e
  rw [map_sum,map_sub,boxConstant,Finset.sum_eq_zero (fun i _ => u i)] at b
  apply recognizeMean (List.ofFn v)
  intro x
  rw [sub_eq_zero.mp b.symm]
  rfl

/-- Equality up to a C¹ periodic three-form on the universal cover.
No integrated four-form identity is assumed. -/
def represents (q : T C → Tensor ℝ C) (s : ℝ) :=
  (∀ i j k l, Continuous (fun t => q t i j k l)) ∧
  ∃ w : (C → ℝ) → Flat C 3, ContDiff ℝ 1 w ∧ periodic w ∧
    ∀ x v, extDeriv w x v =
     read₄ (q (proj x)) (v 0) (v 1) (v 2) (v 3) - s * invariantZ x v

theorem coefficients {q : T C → Tensor ℝ C} {s : ℝ} (h : represents q s) :
    recorded (haar C) q (proportional s) := by
  obtain ⟨c,w,hw,hp,b⟩ := h
  intro i j k l
  have f := c i j k l
  let g : C(T C,ℝ) := ⟨_,f⟩
  have a : Integrable g (haar C) := by
    rw [←integrableOn_univ]
    exact ContinuousOn.integrableOn_compact isCompact_univ f.continuousOn
  refine ⟨f,a,integralExact g w hw hp
    (fun t : Fin 4 => unitCoord (![i,j,k,l] t)) _ ?_⟩
  intro x
  rw [b]
  change read₄ (q (proj x)) (lattice (unitCoord i)) (lattice (unitCoord j))
     (lattice (unitCoord k)) (lattice (unitCoord l)) -
    s * read₄ (zL ℝ) (lattice (unitCoord i)) (lattice (unitCoord j))
      (lattice (unitCoord k)) (lattice (unitCoord l)) = _
  rw [onCoordinates,onCoordinates]
  rfl

theorem uniqueScalar {q : T C → Tensor ℝ C} {s t : ℝ} (h : represents q s) (r : represents q t) :
    s = t := by
  have e := (coefficients h 0 1 2 3).value.symm.trans (coefficients r 0 1 2 3).value
  change s * zL ℝ 0 1 2 3 = t * zL ℝ 0 1 2 3 at e
  rw [firstEntry] at e
  linarith

end
end KSTorus
