import KSFullHolFibres

namespace KSHol
open KSSeed KSTorus Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm

def inputs : AddSubgroup (V → Surface) where
  carrier := {u | ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,P.Space) ω u 0}
  zero_mem' := contMDiffAt_const
  add_mem' := by
    intro f g a b
    change ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,P.Space) ω f 0 at a
    change ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,P.Space) ω g 0 at b
    exact a.add b
  neg_mem' := by
    intro f a
    exact (P.negAnalytic _).comp _ a

abbrev Keys := ↥inputs

theorem smooth (v : Keys) : ContMDiffAt 𝓘(ℂ,V) 𝓘(ℂ,P.Space) ω v.val 0 := v.property

variable (L : LatticeMap)

def point (v : Keys) (x : V) : R2 :=
  lift L (twistIndex (v.val 0)) (localZ (-(v.val 0)) (-(v.val x)))

theorem pointAnalytic (v : Keys) :
    ContDiffAt ℂ ω (fun x => op (point L v x)) 0 := by
  have a := (chartAnalytic (-(v.val 0)) (P.source _)).comp 0 (smooth (-v))
  exact (liftAnalytic L _).contDiffAt.comp 0 a.contDiffAt

theorem pointEntries (v : Keys) (i j : Fin 2) :
    good (fun x => point L v x i j) := by
  apply KSGerm.chart
  have h := contDiffAt_pi.mp ((pointAnalytic L v).clm_apply
    (contDiffAt_const (c:=Pi.single j (1:ℂ)))) i
  simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply] using h

theorem pointOrigin (v : Keys) : point L v 0 = flip L (v.val 0) := rfl

theorem realized (v : Keys) :
    ∀ᶠ x in 𝓝 (0:V), op (point L v x) = localOp L (v.val 0) (v.val x) :=
  ((smooth v).continuousAt.eventually (near L (v.val 0))).mono fun _ h => h.symm

theorem pointSquare (v : Keys) :
    ∀ᶠ x in 𝓝 (0:V), point L v x * point L (-v) x = 1 := by
  filter_upwards [(smooth v).continuousAt.eventually (localFrame (v.val 0))] with x h
  have q := h.2.2
  change localZ (v.val 0) (v.val x) = -(localZ (-(v.val 0)) (-(v.val x))) + _ at q
  rw [point,point,show (-v).val = -v.val from rfl,Pi.neg_apply,Pi.neg_apply,
      neg_neg,neg_neg,negativeCharge]
  apply reflect
  rw [q]
  abel

def germ (v : Keys) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j => KSGerm.mk (pointEntries L v i j)

theorem coherence (v : Keys) : germ L v * germ L (-v) = 1 := by
  ext i j
  by_cases k : i=j
  · subst j
    rw [Matrix.one_apply_eq,Matrix.mul_apply,Fin.sum_univ_two]
    change ((fun y : V => point L v y i 0 * point L (-v) y 0 i +
      point L v y i 1 * point L (-v) y 1 i) : KSGerm.All) = ((fun _ : V => (1:ℂ)) : KSGerm.All)
    apply Germ.coe_eq.mpr
    filter_upwards [pointSquare L v] with x h
    have p := congrArg (fun m : R2 => m i i) h
    simpa only [Matrix.one_apply_eq,Matrix.mul_apply,Fin.sum_univ_two] using p
  rw [Matrix.one_apply_ne k,Matrix.mul_apply,Fin.sum_univ_two]
  change ((fun y : V => point L v y i 0 * point L (-v) y 0 j +
    point L v y i 1 * point L (-v) y 1 j) : KSGerm.All) = ((fun _ : V => (0:ℂ)) : KSGerm.All)
  apply Germ.coe_eq.mpr
  filter_upwards [pointSquare L v] with x h
  have p := congrArg (fun m : R2 => m i j) h
  simpa only [Matrix.one_apply_ne k,Matrix.mul_apply,Fin.sum_univ_two] using p

def actual : KSLocal.Reflection Keys (Fin 2) R := ⟨germ L,coherence L⟩

end
end KSHol