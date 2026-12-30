import RailMatrix
import RailEnds

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K I J : Type*} [Field K] {V : I → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
  {E : I → I → Type*}
  {A : ∀ i j, E i j → (V i →ₗ[K] V j)}
  {B : ∀ i j, E i j → ((J → V i) →ₗ[K] (J → V j))}
  {S : ∀ i, Submodule K (J → V i)}
  {U : ∀ i, Submodule K (V i)}

def Follows (A : ∀ i j, E i j → (V i →ₗ[K] V j))
    (U : ∀ i, Submodule K (V i)) : Prop :=
  ∀ (i j : I) (a : E i j), (U i).map (A i j a) ≤ U j

def expand (J : Type*) (U : ∀ i, Submodule K (V i)) :=
  fun i => copies J (U i)

def Covers (A : ∀ i j, E i j → (V i →ₗ[K] V j))
    (B : ∀ i j, E i j → ((J → V i) →ₗ[K] (J → V j))) :=
  ∀ i j a, Reflects (A i j a) (B i j a)

theorem transport [Fintype J] [DecidableEq J]
    (P Q : ∀ i j, E i j → Matrix J J K)
    (h : ∀ i j a, Q i j a * P i j a = 1) :
    Covers A (fun i j a => blend (P i j a) (A i j a)) :=
  fun i j a => reflects_blend (h i j a) _

theorem upward (h : Covers A B) (hu : Follows A U) :
    Follows B (expand J U) :=
  fun i j a => lift_map (h i j a) (hu i j a)

theorem expand_mono {W : ∀ i, Submodule K (V i)} (h : U ≤ W) :
    expand J U ≤ expand J W := fun i => copies_mono (h i)


variable [Fintype J] [∀ i, FiniteDimensional K (V i)] {n : ℕ}

def sectionAt (n : ℕ) (S : ∀ i, Submodule K (J → V i)) (k : ℕ) (i : I) :
    Submodule K (V i) :=
  Classical.choose (select (count_top_max (S i)) n k width)

theorem chosen (n : ℕ) (S : ∀ i, Submodule K (J → V i)) (k : ℕ) (i : I) :
    Wins n (countAt (S i)) width k (sectionAt n S k i) :=
  Classical.choose_spec (select (count_top_max (S i)) n k width)

theorem downward (h : Covers A B) (hd : ∀ i, finrank K (V i) ≤ n) (hs : Follows B S)
    (k : ℕ) : Follows A (sectionAt n S k) :=
  fun i j a => descend_arrow (measured_exchange (h i j a) (hs i j a)) (hd i)
    le_rfl (chosen n S k i) (chosen n S k j)

theorem nested (hd : ∀ i, finrank K (V i) ≤ n) :
    Antitone (sectionAt n S) :=
  fun _ _ h i => descending (hd i) (fun j => chosen n S j i) h

theorem recover (hd : ∀ i, finrank K (V i) ≤ n) (i : I) :
    ∑ k ∈ range (Fintype.card J * n.factorial), width (sectionAt n S k i) =
      n.factorial * width (S i) :=
  count_formula (hd i) (fun k => chosen n S k i)

theorem sandwich (hd : ∀ i, finrank K (V i) ≤ n) {k : ℕ}
    (hk : k+1 = Fintype.card J * n.factorial) :
    expand J (sectionAt n S k) ≤ S ∧ S ≤ expand J (sectionAt n S 0) :=
  ⟨fun i => last_inside (hd i) hk (chosen n S k i),
    fun i => first_contains (hd i) (chosen n S 0 i)⟩

end
end QuiverTransport
