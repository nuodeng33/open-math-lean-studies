module

public import BCScalar.Main
public import AScalar.Main

/-! PAIR-CHARTS. The common four gates of the original B and C wires, with all readout slots retained. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

structure Prefix where
  x : Two
  l : Two
  r : Two
  u : Two
  v : Three

def Prefix.eight (p : Prefix) := low8 p.x p.l p.r
def Prefix.twelve (p : Prefix) := low12 p.x p.l p.r p.u p.v

lemma Prefix.grow (p : Prefix) : Grow 3 p.eight.rows := low8_grow ..
lemma Prefix.four (p : Prefix) : Via p.eight.rows 8 4 p.twelve.rows := low12_via ..

variable {A W Y Z : Space ℝ} {s : Kind} {P : ℝ[X]}

lemma recover_prefix (h : Stage s A W Y) :
    ∃ p : Prefix, p.x.2 = 0 ∧ W = p.twelve.rows := by
  obtain ⟨a,l,r,rfl⟩ := recover8 h.run h.four
  obtain ⟨u,v,rfl⟩ := recover12 _ _ _ h.four
  exact ⟨⟨(a,0),l,r,u,v⟩,rfl,rfl⟩

lemma finish {b : Pivot Six 32} (h : P ∈ b.rows) (hl : b.all.linear) :
    ∃ off out, b.all.put (C off) out = P := by
  obtain ⟨out,off,he⟩ := b.all.all P h 0
  rw [zero_add] at he
  exact ⟨off,out,by rw [hl];exact he.symm⟩

lemma wire_limit (s : Kind) (b : Pivot Six 32) (h : P ∈ b.rows)
    (hp : ∀ Q ∈ b.rows, Q.natDegree = 32 → BCScalar.Path s Q) :
    BCScalar.coeffs P ∈ closure (BCScalar.outputs s) := by
  let q := b.P
  have ht : Tendsto (fun t => BCScalar.coeffs (MeanPair.move P q t)) (𝓝[≠] (0 : ℝ))
      (𝓝 (BCScalar.coeffs P)) :=
    (BCScalar.encode.continuous.tendsto _).comp (MeanPair.move_limit P q 32)
  apply isClosed_closure.mem_of_tendsto ht
  filter_upwards [MeanPair.remove_one (P.coeff 32)] with t ht
  have hm : MeanPair.move P q t ∈ b.rows := b.rows.add_mem h (b.rows.smul_mem t (newRow _ _))
  have hd : (MeanPair.move P q t).natDegree = 32 := by
    refine le_antisymm (b.cap _ hm) (le_of_not_gt ?_)
    intro hi
    have he := coeff_eq_zero_of_natDegree_lt hi
    rw [MeanPair.move_coeff,show q.coeff 32 = 1 from b.high.coeff,mul_one] at he
    exact ht he
  exact subset_closure ⟨_,hp _ hm hd,rfl⟩

end
end MultiplicationBudget.BCWire
