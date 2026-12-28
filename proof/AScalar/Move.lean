module

public import AScalar.Nearby
public import PairRows.Continuity

/-! MEAN-PAIR. Perturb the ordered frame without dividing by the leading half-difference. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma continuous_quart {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    ContRows (fun t => quart (u t) (v t)) :=
  ((cont_fixed _).add ((cont_C hu).mul (cont_fixed _))).add ((cont_C hv).mul (cont_fixed _))

lemma Frame.cont_vary (x : Frame) : ContRows (fun t => (x.vary t).output) := by
  have ht : ContRows (fun t => (x.vary t).T) :=
    (cont_fixed x.H).mul (continuous_quart (u := fun t => x.d+t) (v := fun t => x.e+t)
      (by fun_prop) (by fun_prop))
  have hf : ContRows (fun t => (x.vary t).F) :=
    (ht.add ((cont_C (t := fun t => x.s+t) (by fun_prop)).mul
      (cont_fixed x.H))).add (cont_fixed x.f)
  have hy : ContRows (fun t => (x.vary t).Y) :=
    hf.mul (continuous_quart (u := fun t => x.a-t) (v := fun t => x.b-t)
      (by fun_prop) (by fun_prop))
  have hm : ContRows (fun t => (x.vary t).M) :=
    hy.add (((cont_fixed (C x.μ)).mul ht).add (cont_fixed x.g))
  have hb : ContRows (fun t => (x.vary t).B) :=
    (((cont_C (t := fun t => x.c+t) (by fun_prop)).mul ht).add
      (cont_fixed (C x.γ*x.H))).add (cont_fixed x.q)
  have hw : ContRows (fun t => (x.vary t).W) :=
    ((cont_fixed (C x.ω)).mul ht).add (cont_fixed x.w)
  exact ((hm.pow 2).sub (hb.pow 2)).add hw

lemma Frame.output_top (x : Frame) : Top 32 x.output := by
  have hv : Cap (addRow (addRow E x.H) x.T) 12 := (oct_cap x.hH).add x.T_center.cap
  have hb : x.B ∈ addRow (addRow E x.H) x.T :=
    (addRow _ _).add_mem ((addRow _ _).add_mem (cMul _ (newRow _ _))
      (oldRow (cMul _ (newRow _ _)))) (oldRow (oldRow x.hq))
  have hw : x.W ∈ addRow (addRow E x.H) x.T := by
    rw [←sameRow x.D_mod]
    exact x.W_mem
  rw [output,sub_eq_add_neg]
  refine (x.M_center.toTop.square.plus ?_).plus ((hv _ hw).trans_lt (by decide))
  rw [natDegree_neg,natDegree_pow]
  have := hv _ hb
  omega

lemma Frame.cont_act (x : Frame) (α τ : ℝ) :
    ContRows (fun t => act α τ (x.vary t).output) :=
  (x.cont_vary.translate (n := 32) (fun _ => (Frame.output_top _).cap)
    (t := fun _ => τ) continuous_const).smul continuous_const

end
end MultiplicationBudget.AScalar
