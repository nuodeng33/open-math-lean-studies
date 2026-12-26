module

public import AScalar.Chain

/-! MEAN-PAIR. Recover all original parameters of a genuine A history, even when the lower determinants vanish. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma low4_rows (a : ℝ) : (low4 (a,0)).rows = E₂ a := by
  change addRow (addRow (inputs ℝ) (X*X))
    ((X*X+C a*X)*(X*X+C 0*X)) = _
  rw [show (X*X+C a*X)*(X*X+C 0*X) = curved a by rw [curved,map_zero];ring,
    ←sq]
  rfl

lemma recover8 (run : Grow 3 U) (h : Via U 8 4 V) :
    ∃ a : ℝ, ∃ l r, U = (low8 (a,0) l r).rows := by
  obtain ⟨q,hq,_,_,_,_,dq,_⟩ := h
  cases run with
  | @step _ W f g before hf hg =>
    have cap : Cap W 4 := before.cap
    have hd := (full_deg cap hq (by omega)).trans dq
    have hfg := deg_product (show 0 < (f*g).natDegree by omega)
    have := cap _ hf
    have := cap _ hg
    have df : f.natDegree = 4 := by omega
    have dg : g.natDegree = 4 := by omega
    obtain ⟨a,ha⟩ := E₂_after before hf df
    have hv := ABCCommon.via hf hg df dg (by decide) (by decide)
    rw [ha,←low4_rows] at hv
    obtain ⟨r,l,he⟩ := (low4 (a,0)).inverse (low4 (a,0)) (fun _ h _ => h) hv
    exact ⟨a,l,r,by rw [ha,←low4_rows];exact he⟩

lemma Pivot.drop {A : Type} (x : Pivot A m) (hf : f ∈ x.rows) (hd : f.natDegree < m) :
    f ∈ x.old :=
  cut x.lower (by rw [x.high.degree];exact Nat.sub_lt x.pos (by decide)) hf
    (by rw [x.high.degree];exact hd)

lemma recover12 (x l r : Two) (h : Via (low8 x l r).rows 8 4 V) :
    ∃ u v, V = (low12 x l r u v).rows := by
  obtain ⟨v,u,he⟩ := (low8 x l r).inverse (low4 x)
    (fun _ hg dg => (low8 x l r).drop hg (by omega)) h
  exact ⟨u,v,he⟩

lemma recover16 (x l r u : Two) (v : Three) (h : Via (low12 x l r u v).rows 12 4 W) :
    ∃ s t, W = (low16 x l r u v s t).rows := by
  obtain ⟨t,s,he⟩ := (low12 x l r u v).inverse (low4 x)
    (fun _ hg dg => (low8 x l r).drop ((low12 x l r u v).drop hg (by omega)) (by omega)) h
  exact ⟨s,t,he⟩

def Slots.linear {A : Type} (s : Slots U A) :=
  ∀ p a, s.put p a = s.put 0 a + p

lemma Slots.linear_next {A : Type} {s : Slots U A} (h : s.linear) (q : ℝ[X]) :
    (s.next q).linear := by
  intro p a
  simp only [Slots.next]
  rw [h p,add_right_comm]

lemma Wiring.value_eq (x : Wiring) : x.value = x.head.all.put 0 x.out + C x.off := by
  have h : x.head.all.linear := by
    apply Slots.linear_next
    apply Slots.linear_next
    apply Slots.linear_next
    apply Slots.linear_next
    apply Slots.linear_next
    apply Slots.linear_next
    intro p a
    simp only [low2,first,zero_add,add_comm]
  exact h _ _

theorem Path.wiring (hp : Path p) : ∃ x : Wiring, x.x.2 = 0 ∧ x.value = p := by
  obtain ⟨_,U,V,W,Y,run,h₄,h₅,h₆,hy⟩ := hp
  obtain ⟨a,l,r,rfl⟩ := recover8 run h₄
  obtain ⟨u,v,rfl⟩ := recover12 _ _ _ h₄
  obtain ⟨s,t,rfl⟩ := recover16 _ _ _ _ _ h₅
  let x := low16 (a,0) l r u v s t
  obtain ⟨j,i,rfl⟩ := x.inverse x (fun _ h _ => h) h₆
  obtain ⟨out,off,he⟩ := (x.gate x j i).all.all p hy 0
  refine ⟨⟨(a,0),l,r,u,v,s,t,i,j,off,out⟩,rfl,?_⟩
  rw [zero_add] at he
  rw [Wiring.value_eq]
  exact he.symm

end
end MultiplicationBudget.AScalar
