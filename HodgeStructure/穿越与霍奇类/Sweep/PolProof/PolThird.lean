import PolFrame
import Mathlib.Tactic.Abel

/-! A coefficient calculation over any divisible additive group.
    The section supplies the integral vanishing on all triples with distinct labels. -/
namespace PolThird
open PolFrame
variable {I V B : Type*} [AddCommGroup V] [AddCommGroup B]
 {d : I → ℕ} {β : V →+ V →+ ℤ} (T : V →+ V →+ V →+ B)

def tested (d : I → ℕ) (β : V →+ V →+ ℤ) : Prop :=
  ∀ (F : Frame d β) i k j, i ≠ k → i ≠ j → k ≠ j →
      ∀ s t w, T (F.dir i s) (F.dir k t) (F.dir j w) = 0

noncomputable def pair (F : Frame d β) (i j : I) (s : Bool) : B :=
   T (F.e i) (F.f i) (F.dir j s)

theorem mixed (h : tested T d β) (F : Frame d β) (i k j : I)
    (hne : i ≠ k) (hi : i ≠ j) (hk : k ≠ j) (s : Bool) :
    T (F.e i) (F.f k) (F.dir j s) = 0 := by
  exact h F i k j hne hi hk true false s

theorem compare (h : tested T d β) (F : Frame d β) (i k j : I)
    (hne : i ≠ k) (hi : i ≠ j) (hk : k ≠ j)
    {b : ℕ} (hd : d k = b*d i) (s : Bool) :
    pair T F k j s = b • pair T F i j s := by
  have hh := mixed T h (F.shear hne hd) k i j (Ne.symm hne) hk hi s
  rw [F.fixed hne hd hi hk s] at hh
  simp [Frame.shear,Frame.left,Frame.right] at hh
  simp [mixed T h F k i j (Ne.symm hne) hk hi s,
    mixed T h F i k j hne hi hk s,sub_zero,zero_sub] at hh
  exact (neg_add_eq_zero.mp hh)

def dividesExcept (d : I → ℕ) : Prop :=
  ∀ j, ∃ i, i ≠ j ∧ ∀ k, k ≠ j → d i ∣ d k

def enough (d : I → ℕ) (B : Type*) [AddCommGroup B] : Prop :=
  ∀ i, Function.Surjective (fun b : B => d i • b)

theorem common (h : tested T d β) (F : Frame d β)
    (he : dividesExcept d) (hd : enough d B) :
    ∃ w : I → Bool → B, ∀ i j, i ≠ j → ∀ s, pair T F i j s = d i • w j s := by
  choose p hp hm using he
  choose w hw using fun j s => hd (p j) (pair T F (p j) j s)
  refine ⟨w,fun i j hij s => ?_⟩
  by_cases hi : p j = i
  · subst i
    exact (hw j s).symm
  obtain ⟨b,hb⟩ := hm j i hij
  have eq := compare T h F (p j) i j hi (hp j) hij (b:=b) (hb.trans (Nat.mul_comm _ _)) s
  rw [eq,← hw j s,hb,Nat.mul_comm,mul_smul]

end PolThird
