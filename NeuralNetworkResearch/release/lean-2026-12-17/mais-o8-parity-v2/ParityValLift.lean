import ParityValSequence
import ParityValQuestion
/-! Componentwise transfer of just the polynomial relations at hand.
No appeal to a general quantifier-elimination or transfer principle. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open Hyperreal Filter

def fromV (x : ℕ → Vec ℝ) : Vec ℝ* :=
  (ofSeq fun i => (x i).1,ofSeq fun i => (x i).2.1,ofSeq fun i => (x i).2.2)

theorem fromV_eq_at {x y : ℕ → Vec ℝ} (h : fromV x=fromV y) :
    ∃ i, x i=y i := by
  have h₁ : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), (x i).1=(y i).1 :=
    Germ.coe_eq.mp (congrArg Prod.fst h)
  have h₂ : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), (x i).2.1=(y i).2.1 :=
    Germ.coe_eq.mp (congrArg (fun z => z.2.1) h)
  have h₃ : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), (x i).2.2=(y i).2.2 :=
    Germ.coe_eq.mp (congrArg (fun z => z.2.2) h)
  obtain ⟨i,ha,hb,hc⟩ := (h₁.and (h₂.and h₃)).exists
  exact ⟨i,Prod.ext ha (Prod.ext hb hc)⟩

theorem fromV_walk (z t : ℕ → ℝ) (G E : ℤ) (p q : ℕ → ℤ) (x : ℕ → Vec ℝ) (n : ℕ) :
    walk (ofSeq z) (ofSeq t) G E p q (fromV x) n =
    fromV (fun i => walk (z i) (t i) G E p q (x i) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [walk,ih,step,seq_int]
    rfl

variable {z t : ℕ → ℝ} {G E U V : ℤ} {p q : ℕ → ℤ} {x : ℕ → Vec ℝ} {n : ℕ}

theorem fromV_returns (h : ∀i, Returns (z i) (t i) G E p q (x i) n) :
    Returns (ofSeq z) (ofSeq t) G E p q (fromV x) n := by
  choose r hr using h
  refine ⟨ofSeq r,?_⟩
  rw [fromV_walk]
  exact congrArg fromV (funext hr)

theorem fromV_cut (h : ∀i, OnCut (slope ℝ G E U V) (x i)) :
    OnCut (slope ℝ* G E U V) (fromV x) := by
  simp only [OnCut,slope,seq_int]
  exact congrArg ofSeq (funext h)

theorem fromV_first (h : ∀i, (x i).1=1) : (fromV x).1=1 :=
  congrArg ofSeq (funext h)

theorem fromV_hit (h : ∀i, hit (G:ℝ) E U V (x i)=0) :
    hit (G:ℝ*) E U V (fromV x)=0 := by
  simp only [hit,seq_int]
  exact congrArg ofSeq (funext h)

#print axioms fromV_returns
end MAIS.CoinLine.Parity.Val
