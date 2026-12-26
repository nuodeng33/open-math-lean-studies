module

public import MatrixCertificates.MultiplicationOcticBasis
public import Mathlib.Data.List.Forall2

@[expose] public section

namespace MultiplicationBudget.Classify32
open Polynomial MultiplicationBudget.Normal HighStrip
noncomputable section

def WS (g h : ℝ[X]) (m : ℕ) : Space ℝ :=
  Submodule.span ℝ {p | ∃ a b c d, a+b+c+d ≤ m ∧ p=word g h a b c d}

theorem wm (g h : ℝ[X]) (m a b c d : ℕ) (bound : a+b+c+d≤m) :
    word g h a b c d ∈ WS g h m := Submodule.subset_span ⟨a,b,c,d,bound,rfl⟩

theorem w1 (g h : ℝ[X]) (m : ℕ) : (1:ℝ[X])∈WS g h m := by
  simpa [word] using wm g h m 0 0 0 0 (by omega)

theorem wmono {g h : ℝ[X]} {m n : ℕ} (hh:m≤n) : WS g h m ≤ WS g h n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,b,c,d,bnd,rfl⟩
  exact wm g h n a b c d (bnd.trans hh)

theorem wmul {g h a b : ℝ[X]} {n m : ℕ} (ha : a∈WS g h n) (hb : b∈WS g h m) :
    a*b∈WS g h (n+m) := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,j,k,l,bnd,rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨i',j',k',l',bnd',rfl⟩ := hb
      convert wm g h (n+m) (i+i') (j+j') (k+k') (l+l') (by omega) using 1
      simp only [word,pow_add]; ring
    | zero => simp
    | add x y _ _ hx hy => simpa only [mul_add] using (WS g h _).add_mem hx hy
    | smul r x _ hx => simpa only [mul_smul_comm] using (WS g h _).smul_mem r hx
  | zero => simp
  | add x y _ _ hx hy => simpa only [add_mul] using (WS g h _).add_mem hx hy
  | smul r x _ hx => simpa only [smul_mul_assoc] using (WS g h _).smul_mem r hx

def Ordinary (g h : ℝ[X]) (bs : List ℝ[X]) (lev : List ℕ) :=
  List.Forall₂ (fun p d=>p∈WS g h d) bs lev

def maxOrd (lev : List ℕ) := lev.foldr max 0
def accessible (lev : List ℕ) (i : ℕ) := maxOrd (lev.drop (lev.length-i))

theorem ord_span {g h : ℝ[X]} {bs : List ℝ[X]} {lev : List ℕ}
    (ok : Ordinary g h bs lev) : spanList bs ≤ WS g h (maxOrd lev) := by
  induction ok with
  | nil =>
    apply Submodule.span_le.mpr
    rintro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact w1 g h (maxOrd [])
  | @cons a b l r ha hr ih =>
    refine sup_le (ih.trans (wmono (show maxOrd r≤maxOrd (b::r) from le_max_right _ _))) ?_
    · apply Submodule.span_le.mpr
      rintro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact wmono (show b≤maxOrd (b::r) from le_max_left _ _) ha

theorem ordinary_factor {g h : ℝ[X]} {bs : List ℝ[X]} {lev : List ℕ}
    (ok : Ordinary g h bs lev) (i : ℕ) (xs : List ℝ) :
    Normal.factor bs i xs ∈ WS g h (accessible lev i) := by
  have same := List.Forall₂.length_eq ok
  have sub : Ordinary g h (bs.drop (bs.length-i)) (lev.drop (lev.length-i)) := by
    rw [←same]
    exact List.forall₂_drop _ ok
  apply ord_span sub
  unfold Normal.factor
  cases bs.drop (bs.length-i) with
  | nil => exact one_mem _
  | cons b bs => exact (spanList (b::bs)).add_mem (head_mem b bs) (tail_le b bs (linearPart_mem bs xs))

theorem remaining_ordinary {g h : ℝ[X]} {m : ℕ} {p : ℝ[X]} {V : Space ℝ} {n : ℕ}
    (prog : Computes V n p) (contained : V≤WS g h m) : p∈WS g h (2^n*m) := by
  induction prog generalizing m with
  | finish hp => simpa using contained hp
  | @gate V n p a b ha hb _ ih =>
    have ins : V ⊔ Submodule.span ℝ {a*b} ≤ WS g h (m+m) := by
      apply sup_le (contained.trans (wmono (by omega)))
      apply Submodule.span_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact wmul (contained ha) (contained hb)
    rw [show 2^(n+1)*m=2^n*(m+m) by ring]
    exact ih ins

theorem prefix_levels (c u v w : ℝ) :
    Ordinary (G c) (H c u v w) [H c u v w,G c,X^2,X] [1,1,1,1] := by
  let g:=G c
  let h:=H c u v w
  have hg := wm g h 1 0 0 1 0 (by decide)
  have hh := wm g h 1 0 0 0 1 (by decide)
  have hx := wm g h 1 1 0 0 0 (by decide)
  have hx2 := wm g h 1 0 1 0 0 (by decide)
  simp only [word,pow_zero,pow_one,one_mul,mul_one] at hg hh hx hx2
  exact .cons hh (.cons hg (.cons hx2 (.cons hx .nil)))

end
end MultiplicationBudget.Classify32
