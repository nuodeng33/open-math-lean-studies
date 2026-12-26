module

public import MeanPair.Main
public import PairPrefix.Translate
public import PairPrefix.Center

/-! MEAN-PAIR §4. Genuine six-product histories with a twelve-plus-four fifth product and two final sixteens. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

def Path (p : ℝ[X]) := p.natDegree = 32 ∧
  ∃ U V W Y, Grow 3 U ∧ Via U 8 4 V ∧ Via V 12 4 W ∧ Via W 16 16 Y ∧ p ∈ Y

def FromE (p : ℝ[X]) := p.natDegree = 32 ∧
  ∃ H V W Y, Centered 8 H ∧ Via (addRow E H) 8 4 V ∧
    Via V 12 4 W ∧ Via W 16 16 Y ∧ p ∈ Y

def act (α t : ℝ) (p : ℝ[X]) := α • taylor t p

variable {H D M Q S f g w p q F G : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}

theorem Path.computes (h : Path p) : Computes (inputs ℝ) 6 p := by
  obtain ⟨_,_,_,_,_,h₃,h₄,h₅,h₆,hp⟩ := h
  exact (h₆.grow (h₅.grow (h₄.grow h₃))).computes hp

lemma FromE.path (h : FromE p) : Path p := by
  obtain ⟨hd,H,V,W,Y,h₃,h₄,h₅,h₆,hp⟩ := h
  exact ⟨hd,_,V,W,Y,three h₃.toTop.monic h₃.toTop.degree h₃.center,h₄,h₅,h₆,hp⟩

lemma moved_via (t : ℝ) (h : Via U m n V) :
    Via (PairPrefix.move t U) m n (PairPrefix.move t V) := by
  obtain ⟨f,hf,g,hg,mf,mg,df,dg,rfl⟩ := h
  have ht (p : ℝ[X]) (hp : p.Monic) : (taylor t p).Monic := by
    rw [Monic.def,leadingCoeff_taylor];exact hp
  exact ⟨_,PairPrefix.move_row t hf,_,PairPrefix.move_row t hg,ht f mf,ht g mg,
    (natDegree_taylor f t).trans df,(natDegree_taylor g t).trans dg,
    by rw [PairPrefix.move_extend,taylor_mul]⟩

theorem Path.affine (h : Path p) (hα : α ≠ 0) (t : ℝ) : Path (act α t p) := by
  obtain ⟨hd,_,_,_,_,h₃,h₄,h₅,h₆,hp⟩ := h
  exact ⟨by rw [act,natDegree_smul _ hα,natDegree_taylor,hd],_,_,_,_,
    PairPrefix.move_grow t h₃,moved_via t h₄,moved_via t h₅,moved_via t h₆,
    (PairPrefix.move _ _).smul_mem α (PairPrefix.move_row _ hp)⟩

end
end MultiplicationBudget.AScalar
