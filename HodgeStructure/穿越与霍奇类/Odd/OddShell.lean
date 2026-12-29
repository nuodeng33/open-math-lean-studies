import OddTower
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace OddCube
variable {V W : Type}

variable {d : ℕ}

abbrev Cube (d : ℕ) := Fin d → ℝ

def Shell (i : ℕ) (x : Cube d) : Prop :=
  (∀ j, |x j| ≤ 1) ∧ (∃ j, |x j| = 1) ∧ (∀ j, i < j.val → x j = 0)

def Tiny (ε : ℝ) (i : ℕ) (l : List (Cube d)) : Prop :=
  (∀ x ∈ l, Shell i x) ∧ (∀ x ∈ l, ∀ y ∈ l, ∀ j, x j ≤ y j + ε)

theorem cap_mono {i k : ℕ} {ε : ℝ} {l : List (Cube d)} (hi : i ≤ k)
    (hl : Tiny ε i l) : Tiny ε k l :=
  ⟨fun x hx => ⟨(hl.1 x hx).1,(hl.1 x hx).2.1, fun j h =>
    (hl.1 x hx).2.2 j (hi.trans_lt h)⟩,hl.2⟩

theorem reflect {i : ℕ} {ε : ℝ} {l : List (Cube d)} (hl : Tiny ε i l) :
    Tiny ε i (l.map Neg.neg) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h,g,r⟩ := hl.1 _ hy
    simp only [Shell,Pi.neg_apply,abs_neg,neg_eq_zero]
    exact ⟨h,g,r⟩
  · intro x hx y hy j
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    simp only [Pi.neg_apply]
    linarith [hl.2 b hb a ha j]

def clip (r x : ℝ) := max (-r) (min r x)

theorem clipped {x y a b u : ℝ} (h : x ≤ y+u)
    (h1 : a ≤ b+u) (h2 : b ≤ a+u) : clip a x ≤ clip b y+u := by
  unfold clip
  rw [← max_add_add_right, ← min_add_add_right]
  exact max_le_max (by linarith) (min_le_min h1 h)

theorem clipBound {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |clip a x| ≤ a :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clipFull {x : ℝ} (h : |x| ≤ 1) : clip 1 x = x := by
  rw [clip,min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clipZero (x : ℝ) : clip 0 x = 0 := by
  rw [clip, neg_zero,max_eq_left (min_le_left _ _)]

def tilt (j : Fin d) (a b : ℝ) (x : Cube d) : Cube d :=
  fun k => if k = j then a else clip b (x k)

theorem tiltBound {j : Fin d} {a b : ℝ} {x : Cube d} (hx : Shell i x)
    (hj : j.val = i+1) (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b)
    (hb' : b ≤ 1) (he : a = 1 ∨ b = 1) : Shell (i+1) (tilt j a b x) := by
  refine ⟨?_,?_,?_⟩
  · intro k
    unfold tilt
    split
    · rwa [abs_of_nonneg ha]
    · exact (clipBound hb _).trans hb'
  · rcases he with e|e
    · exact ⟨j,by simp [tilt,e]⟩
    obtain ⟨k,hk⟩ := hx.2.1
    have h : k ≠ j := by
      intro he
      rw [he, hx.2.2 j (by omega),abs_zero] at hk
      exact zero_ne_one hk
    exact ⟨k,by rw [tilt,ite_eq_right h,e,clipFull hk.le,hk]⟩
  · intro k hk
    have hn : k ≠ j := by intro e; rw [e,hj] at hk; omega
    rw [tilt,ite_eq_right hn,hx.2.2 _ (by omega),clip,min_eq_right hb,
      max_eq_right (neg_nonpos.mpr hb)]

end OddCube
