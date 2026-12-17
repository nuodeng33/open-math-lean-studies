module

public import GroupDecayPalomarNumerals

public import MAISDecayWeights

@[expose] public section

/-! The physical balanced detectors in the S₅ table. Unlike output-only
replication, dividing the boost recomputes both input and output heights. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical

structure Cell where
  A : S5 → Prop
  B : S5 → Prop
  D : S5 → Prop
  q : ℝ
  k : ℝ

namespace Cell
variable (j : Cell)

def Good := 0 < j.q ∧ j.q < 1 ∧ 0 < j.k ∧ (∃ a, j.A a) ∧ (∃ b, j.B b)
def L :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  Real.sqrt (2 / (j.q * (1 - j.q)))
def h :=
  letI : (2 : ℕ).AtLeastTwo := groupPalomarNat2
  Real.sqrt (j.k / (2 * j.L))
def u (a : S5) := if j.A a then j.h else -j.h
def v (b : S5) := if j.B b then j.h else -j.h
def dir (c : S5) := (if j.D c then (1:ℝ) else 0) - j.q
def w (c : S5) := j.h * j.L * j.dir c
def output (a b c : S5) := if j.A a ∧ j.B b then j.k * j.dir c else 0

theorem Lpos (hj : j.Good) : 0 < j.L :=
  Real.sqrt_pos.mpr (div_pos (by norm_num) (mul_pos hj.1 (sub_pos.mpr hj.2.1)))

theorem hpos (hj : j.Good) : 0 < j.h :=
  Real.sqrt_pos.mpr (div_pos hj.2.2.1 (mul_pos (by norm_num) (j.Lpos hj)))

theorem balanced (hj : j.Good) : 2*j.h^2*j.L = j.k := by
  have hu := j.Lpos hj
  have ht := hj.2.2.1
  unfold h
  rw [Real.sq_sqrt (by positivity)]
  field_simp

theorem active (hj : j.Good) {a b : S5} (ha : j.A a) (hb : j.B b) :
    0 < j.u a + j.v b := by
  simp only [u,v,ha,hb,if_true]
  exact add_pos (j.hpos hj) (j.hpos hj)

theorem logits (hj : j.Good) (a b c : S5) :
    j.w c * max 0 (j.u a + j.v b) = j.output a b c := by
  have hp := j.hpos hj
  by_cases ha : j.A a <;> by_cases hb : j.B b
  · rw [max_eq_right (j.active hj ha hb).le]
    simp only [w,u,v,output,ha,hb,true_and,if_true]
    rw [← j.balanced hj]
    ring
  · simp [output,u,v,ha,hb]
  · simp [output,u,v,ha,hb]
  · have hh : -j.h + -j.h ≤ 0 := by linarith
    simp [output,u,v,ha,hb,max_eq_left hh]

def slice (n : ℕ) := { j with k := j.k / (n+1) }

theorem slice_good (hj : j.Good) (n : ℕ) : (j.slice n).Good :=
  ⟨hj.1,hj.2.1,div_pos hj.2.2.1 (by positivity),hj.2.2.2⟩

theorem slice_out (n : ℕ) (a b c : S5) :
    (j.slice n).output a b c = j.output a b c / (n+1) := by
  unfold output slice dir
  simp only
  split_ifs <;> ring

end Cell

variable {J : Type} [Fintype J]

def network (C : J → Cell) : Weights J S5 :=
  (fun j => (C j).u,fun j => (C j).v,fun j => (C j).w)

def sumScore (C : J → Cell) (a b c : S5) := ∑ j, (C j).output a b c

theorem network_realizes (C : J → Cell) (hc : ∀ j, (C j).Good)
    {f : S5 → ℝ} (hs : ∀ a b c, sumScore C a b c = f (error a b c)) :
    realizes (network C) f := by
  intro a b c
  rw [← hs]
  unfold sumScore network networkLogits
  exact Finset.sum_congr rfl fun j _ => (C j).logits (hc j) a b c

def split (C : J → Cell) (i : J) (n : ℕ) : J ⊕ Fin n → Cell :=
  Sum.elim (fun j => if j = i then (C j).slice n else C j) (fun _ => (C i).slice n)

omit [Fintype J] in
theorem split_good {C : J → Cell} (hc : ∀ j, (C j).Good) (i : J) (n : ℕ) :
    ∀ j, (split C i n j).Good := by
  rintro (j|j)
  · simp only [split,Sum.elim_inl]
    split_ifs
    · exact (C j).slice_good (hc j) n
    · exact hc j
  · exact (C i).slice_good (hc i) n

theorem split_score (C : J → Cell) (i : J) (n : ℕ) (a b c : S5) :
    sumScore (split C i n) a b c = sumScore C a b c := by
  have h (j : J) :
      (if j = i then (C j).slice n else C j).output a b c =
      (C j).output a b c - if j = i then n*((C j).output a b c/(n+1)) else 0 := by
    split_ifs
    · rw [Cell.slice_out]
      field_simp
      ring
    · simp
  unfold sumScore split
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,h,Cell.slice_out,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem split_realizes {C : J → Cell} (hc : ∀ j, (C j).Good)
    {f : S5 → ℝ} (hs : ∀ a b c, sumScore C a b c = f (error a b c)) (i : J) (n : ℕ) :
    realizes (network (split C i n)) f :=
  network_realizes _ (split_good hc i n) (fun a b c => (split_score C i n a b c).trans (hs a b c))

#print axioms Cell.balanced
#print axioms split_realizes
end
end MAIS.CosetSelection
