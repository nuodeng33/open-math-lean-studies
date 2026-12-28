module

public import KhanSieve.RepeatBound
public import KhanSieve.Pass

/-! Lift an actual circuit history to a tracked path with its field of definition. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

structure Recorded {K : Type} [Field K] [CharZero K] (V : Space K) (D : Finset ℕ) (k e : ℕ) (s : Finset K)
    (v : Move) : Prop where
  path : Path D k e v
  piv : Pivots V D
  field : Defined (generated s) V
  cost : s.card + e + k ≤ k^2

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}

variable {K : Type} [Field K] [CharZero K] {V W : Space K} {p w f g F G : K[X]}
  {s : Finset K} {v₀ : Move}

theorem Recorded.next (h : Recorded V D k e s v₀) (hist : History b k V)
    (hf : Clean V f) (hg : Clean V g) (ord : g.natDegree ≤ f.natDegree)
    (out : f*g ∉ V) :
    ∃ z t, Recorded (adjoin V (f*g)) (insert z D) (k+1)
      (e + fee D k f.natDegree g.natDegree z) t ⟨f.natDegree,g.natDegree,z⟩ ∧
      Choice D f.natDegree g.natDegree z := by
  obtain ⟨w,u,hw,hz,le,mon,eu,ez,rows,adj,pnext⟩ :=
    monic_remainder h.piv out h.path.track.fixed.1
  have ok := Choice.of_pair hf hg h.piv (by omega) hw hz le
  have cap := repeat_bound hist h.piv hf hg out hw hz
  obtain ⟨t,paid,dt⟩ := pay_fee hf hg h.piv hw h.field
    h.path.track.card h.path.track.fixed.1 rfl mon eu ez rows adj
  exact ⟨_,t,⟨h.path.step ok cap,pnext,dt,by nlinarith only [h.cost,paid]⟩,ok⟩

def hasPath (V : Space K) (k : ℕ) := ∃ D e s v, Recorded V D k e s v

theorem extend_path (h : hasPath V k) (hist : History b k V)
    (hp : p ∈ V) (hw : w ∈ V) (ord : w.natDegree ≤ p.natDegree)
    (out : p*w ∉ V) : hasPath (adjoin V (p*w)) (k+1) := by
  obtain ⟨D,e,s,v,r⟩ := h
  obtain ⟨f,g,hf,hg,ef,eg,h₀,eq⟩ := normalize_pair (unit_mem hist) hp hw out
  obtain ⟨z,t,r',_⟩ := r.next hist hf hg (by omega) h₀
  rw [eq]
  exact ⟨_,_,_,_,r'⟩

theorem history_path (hist : History b k V) : hasPath V k := by
  induction hist with
  | start => exact ⟨_,_,∅,_,.start,pivot_inputs _,inputs_defined _,by simp⟩
  | @step k V p w old hp hw _ fresh ih =>
    rcases le_total w.natDegree p.natDegree with le|le
    · exact extend_path ih old hp hw le fresh
    rw [mul_comm] at fresh ⊢
    exact extend_path ih old hw hp le fresh

end
end MultiplicationBudget.KhanSieve
