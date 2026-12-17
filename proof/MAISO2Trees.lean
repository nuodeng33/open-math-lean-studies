module

public import MAISO2Matrix

@[expose] public section

/-! Complete finite enumeration of binary query trees up to a fixed budget.
Q is the full query type, U a finite grid, T the rounded reports.
The tree is evaluated on grid column payoffs with no model-class oracle. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
variable {T I U : Type} {ζ : ℝ}

def Tree (U T : Type) : ℕ → Type
  | 0 => T
  | n+1 => T ⊕ (U × Tree U T n × Tree U T n)

instance treeFinite [Finite U] [Finite T] (n : ℕ) : Finite (Tree U T n) := by
  induction n with
  | zero => rw [Tree]; infer_instance
  | succ n ih => rw [Tree]; infer_instance

instance treeFintype [Finite U] [Finite T] (n : ℕ) : Fintype (Tree U T n) :=
  Fintype.ofFinite _

def endAt (t : T) : (n : ℕ) → Tree U T n
  | 0 => t
  | _+1 => Sum.inl t

instance treeNonempty [Nonempty T] (n : ℕ) : Nonempty (Tree U T n) :=
  ⟨endAt (Classical.arbitrary T) n⟩

def fork {n : ℕ} (q : U) (s t : Tree U T n) : Tree U T (n+1) := Sum.inr (q,s,t)

def game (p : I → U → ℝ) (L : T → I → ℝ) : (n : ℕ) → Tree U T n → I → ℝ
  | 0,t => L t
  | n+1,t => Sum.elim L (fun z => fun i =>
      (1-p i z.1)*game p L n z.2.1 i+p i z.1*game p L n z.2.2 i) t

theorem game_end (p : I → U → ℝ) (L : T → I → ℝ) (n : ℕ) (t : T) :
    game p L n (endAt t n) = L t := by
  cases n <;> rfl

theorem game_bounds {p : I → U → ℝ} {L : T → I → ℝ}
    (hp : ∀ i q, p i q ∈ Icc (0:ℝ) 1) (hL : ∀ t i, L t i ∈ Icc (0:ℝ) 1)
    (n : ℕ) (t : Tree U T n) (i : I) : game p L n t i ∈ Icc (0:ℝ) 1 := by
  induction n with
  | zero => exact hL t i
  | succ n ih =>
    change T ⊕ (U × Tree U T n × Tree U T n) at t
    rcases t with t|⟨q,u,v⟩
    · exact hL t i
    · obtain ⟨h0,h1⟩ := hp i q
      change (1-p i q)*game p L n u i+p i q*game p L n v i ∈ _
      exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr h1) (ih u).1) (mul_nonneg h0 (ih v).1),
        by linarith [mul_le_mul_of_nonneg_left (ih u).2 (sub_nonneg.mpr h1),
          mul_le_mul_of_nonneg_left (ih v).2 h0]⟩

theorem toss_error {p q u v s t B d : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (hq : |q-p| ≤ d) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (h1 : s ≤ u+B) (h2 : t ≤ v+B) :
    (1-q)*s+q*t ≤ (1-p)*u+p*v+(B+d) := by
  have he : |(q-p)*(t-s)| ≤ d := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_le]; constructor <;>
      linarith [hs.1,hs.2,ht.1,ht.2])).trans hq
  linarith only [le_abs_self ((q-p)*(t-s)),he,
    mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp.2),mul_le_mul_of_nonneg_left h2 hp.1]

#print axioms game_bounds
#print axioms toss_error

end
end MAIS.O2.Radius
