import RankCompetition.TR05.Response
import RankCompetition.TR05.PencilSweep

/-! An explicit point of the tangential join. Two modes carry the
row and column labels. One further mode carries distinct slopes.
All remaining coordinates are initially at their pivot values. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}
open Finset
open RankCompetition.TR05.Pencil

structure Layout (n : Fin d → ℕ) (r : ℕ) where
  p : Entry n
  a : Fin r
  b : Fin r
  sep : a ≠ b
  A : Fin d
  B : Fin d
  C : Fin d
  ab : A ≠ B
  ac : A ≠ C
  bc : B ≠ C
  e : Fin (n A)
  e0 : e ≠ p A
  f : Fin r ↪ Fin (n B)
  g : Fin r ↪ Fin (n C)
  fo : f a = p B
  gz : g a = p C

namespace Layout
variable (H : Layout n r)

def slope (l : Fin r) := (l.val:ℝ)+1

theorem slope_ne (l : Fin r) : slope l ≠ 0 := by unfold slope; positivity

theorem slope_inj : Function.Injective (slope (r:=r)) := by
  intro l k h
  unfold slope at h
  exact Fin.ext (by exact_mod_cast add_right_cancel h)

def frame : Frame (Fin r) (Fin (n H.B)) (Fin (n H.C)) where
  s := ordinary H.a H.b
  o := H.p H.B
  p := H.f H.b
  z := H.p H.C
  q := H.g H.b
  op := by rw [←H.fo];exact H.f.injective.ne H.sep
  zq := by rw [←H.gz];exact H.g.injective.ne H.sep
  f := H.f
  g := H.g
  w := slope
  fi := H.f.injective
  gi := H.g.injective
  wi := slope_inj
  fo l h := by rw [←H.fo];exact H.f.injective.ne (mem_erase.mp (mem_erase.mp h).2).1
  fp l h := H.f.injective.ne (mem_erase.mp h).1
  gz l h := by rw [←H.gz];exact H.g.injective.ne (mem_erase.mp (mem_erase.mp h).2).1
  gq l h := H.g.injective.ne (mem_erase.mp h).1
  wn l _ := slope_ne l

def fill (c : ℝ) (j : Fin (n H.B)) (k : Fin (n H.C)) : Directions n :=
  Function.update (Function.update (Function.update (fun m => fun _ : Fin (n m) => (0:ℝ))
    H.A (fun i => c * mark i H.e)) H.B (fun i => mark i j)) H.C (fun i => mark i k)

def profile (l : Fin r) : Directions n :=
  if l = H.a then H.fill 1 (H.f H.b) (H.g H.b) else
    if l = H.b then 0 else H.fill (slope l) (H.f l) (H.g l)

def sample : Space H.p r := WithLp.toLp 2 fun z =>
  match z.2 with
  | none => if z.1 ∈ H.frame.s then 1 else 0
  | some ⟨j,u⟩ => H.profile z.1 j u.val

theorem off_ab {l} (hl : l ∈ H.frame.s) : l ≠ H.a ∧ l ≠ H.b :=
  ⟨(mem_erase.mp (mem_erase.mp hl).2).1,(mem_erase.mp hl).1⟩

theorem amp_a : H.sample (time H.p H.a) = 0 := by simp [sample,time,frame,ordinary]
theorem amp_b : H.sample (time H.p H.b) = 0 := by simp [sample,time,frame,ordinary]
theorem amp {l} (hl : l ∈ H.frame.s) : H.sample (time H.p l) = 1 := by
  simp [sample,time,hl]

theorem prof_pivot (l : Fin r) (m : Fin d) : H.profile l m (H.p m) = 0 := by
  have h (l) (hl : l ≠ H.a) (c) : H.fill c (H.f l) (H.g l) m (H.p m) = 0 := by
    have hL : H.p H.B ≠ H.f l := H.fo ▸ H.f.injective.ne hl.symm
    have hR : H.p H.C ≠ H.g l := H.gz ▸ H.g.injective.ne hl.symm
    by_cases hc : m=H.C
    · subst m;simp [fill,mark,hR]
    by_cases hb : m=H.B
    · subst m;simp [fill,hc,mark,hL]
    by_cases ha : m=H.A
    · subst m;simp [fill,hc,hb,mark,H.e0.symm]
    simp [fill,hc,hb,ha]
  unfold profile
  split_ifs
  · exact h _ H.sep.symm _
  · rfl
  · exact h _ (by assumption) _

theorem move_sample (l : Fin r) (j : Fin d) (k : Fin (n j)) :
    move H.sample l j k = H.profile l j k := by
  by_cases h : k=H.p j
  · subst k; rw [move_pivot,prof_pivot]
  · simp [move,h,sample]

theorem base_sample (l : Fin r) (j : Fin d) (k : Fin (n j)) :
    base H.sample l j k = mark k (H.p j) + H.profile l j k := by
  by_cases h : k=H.p j
  · subst k; rw [base_pivot,prof_pivot];simp [mark]
  · simp [base,factor,anchors,mark,h,sample]

theorem base_b (j : Fin d) (k : Fin (n j)) :
    base H.sample H.b j k = mark k (H.p j) := by
  rw [base_sample]
  simp [profile,H.sep.symm]

theorem move_aA (i : Fin (n H.A)) : move H.sample H.a H.A i = mark i H.e := by
  rw [move_sample];simp [profile,fill,H.ab,H.ac]
theorem move_aB (j : Fin (n H.B)) : move H.sample H.a H.B j = mark j (H.f H.b) := by
  rw [move_sample];simp [profile,fill,H.bc]
theorem move_aC (k : Fin (n H.C)) : move H.sample H.a H.C k = mark k (H.g H.b) := by
  rw [move_sample];simp [profile,fill]

theorem ord_A {l} (hl : l ∈ H.frame.s) (i : Fin (n H.A)) :
    base H.sample l H.A i = mark i (H.p H.A) + slope l * mark i H.e := by
  rw [base_sample]
  simp [profile,(H.off_ab hl).1,(H.off_ab hl).2,fill,H.ab,H.ac]
theorem ord_B {l} (hl : l ∈ H.frame.s) (j : Fin (n H.B)) :
    base H.sample l H.B j = H.frame.L l j := by
  rw [base_sample]
  simp [profile,(H.off_ab hl).1,(H.off_ab hl).2,fill,H.bc,Frame.L,frame]
theorem ord_C {l} (hl : l ∈ H.frame.s) (k : Fin (n H.C)) :
    base H.sample l H.C k = H.frame.R l k := by
  rw [base_sample]
  simp [profile,(H.off_ab hl).1,(H.off_ab hl).2,fill,Frame.R,frame]

end Layout
end Pair
end RankCompetition.TR05
