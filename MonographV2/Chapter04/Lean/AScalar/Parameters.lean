module

public import AScalar.Distance
public import MatrixCertificates.MultiplicationRank32Model

/-! MEAN-PAIR. Represent each register by its nonconstant slots, with a freely chosen initial summand. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


structure Slots (U : Space ℝ) (A : Type) where
  put : ℝ[X] → A → ℝ[X]
  one : (1:ℝ[X]) ∈ U
  mem : ∀ p a, put p a - p ∈ U
  all : ∀ p ∈ U, ∀ q, ∃ a c, q+p = put q a + C c

variable {A B : Type}

def first : Slots (inputs ℝ) ℝ where
  put p a := p + C a * X
  one := entryOne
  mem p a := by rw [add_sub_cancel_left];exact cMul _ entryX
  all p hp q := by
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hp
    refine ⟨b,a,?_⟩
    simp only [smul_eq_C_mul]
    ring

def Slots.next (S : Slots U A) (q : ℝ[X]) : Slots (addRow U q) (A × ℝ) where
  put p a := S.put p a.1 + C a.2*q
  one := oldRow S.one
  mem p a := by
    rw [add_sub_right_comm]
    exact (addRow U q).add_mem (oldRow (S.mem _ _)) (cMul _ (newRow _ _))
  all p hp r := by
    obtain ⟨y,hy,b,rfl⟩ := splitRow hp
    obtain ⟨a,c,h⟩ := S.all y hy r
    refine ⟨(a,b),c,?_⟩
    rw [smul_eq_C_mul,←add_assoc,h,add_right_comm]

lemma Slots.insert (S : Slots U A) (hp : p ∈ V) (sub : U ≤ V) (a : A) :
    S.put p a ∈ V := by
  simpa only [sub_add_cancel] using V.add_mem (sub (S.mem p a)) hp

lemma Slots.top (S : Slots U A) (cap : Cap U n) (hd : n < m) (hp : Top m p) (a : A) :
    Top m (S.put p a) := by
  have h := hp.plus ((cap _ (S.mem p a)).trans_lt hd)
  rwa [add_comm,sub_add_cancel] at h

lemma Slots.extract (S : Slots U A) (cap : Cap U n) (hd : n < m)
    (hp : Top m p) (hf : f ∈ addRow U p) (df : f.natDegree = m) (mf : f.Monic) :
    ∃ a c, f = S.put p a + C c := by
  have h := high_rep cap hf (by omega) mf hp.monic
  simpa only [add_sub_cancel] using S.all _ h p

lemma erase_constants (hf : f ∈ V) (hg : g ∈ V)
    (he : f = F+C a) (hk : g = G+C b) (h₁ : (1:ℝ[X]) ∈ V) :
    addRow V (f*g) = addRow V (F*G) := by
  apply sameRow
  rw [show f*g-F*G = C a*g+C b*f-C (a*b) by rw [he,hk,map_mul];ring]
  exact V.sub_mem (V.add_mem (cMul _ hg) (cMul _ hf)) (const_mem h₁ _)

end
end MultiplicationBudget.AScalar
