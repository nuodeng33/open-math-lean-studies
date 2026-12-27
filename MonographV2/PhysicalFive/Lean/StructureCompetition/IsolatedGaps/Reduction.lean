module

public import StructureCompetition.IsolatedGaps.Prefixes
public import StructureCompetition.PencilSelection.ReducedBasis

/-! Eliminating pivot coefficients in descending order gives a unique complement. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def Off (D : Finset ℕ) (p : ℝ[X]) := ∀ i ∈ D, p.coeff i = 0

def trim (d : ℕ) (g x : ℝ[X]) := x - x.coeff d • g

structure Rule (V : Reg) (D : Finset ℕ) (f : ℝ[X] → ℝ[X]) : Prop where
  difference : ∀ p, p - f p ∈ V
  cleared : ∀ p, Off D (f p)
  shape : ∀ p ∈ V, p ≠ 0 → p.natDegree ∈ D

variable {V : Reg} {D : Finset ℕ} {f : ℝ[X] → ℝ[X]} {p q : ℝ[X]}

lemma Off.sub (h : Off D p) (g : Off D q) : Off D (p-q) := by
  intro i hi
  rw [coeff_sub,h _ hi,g _ hi,sub_self]

lemma Rule.zero (r : Rule V D f) (hv : p ∈ V) (h : Off D p) : p = 0 := by
  by_contra hn
  exact leadingCoeff_ne_zero.mpr hn (h _ (r.shape p hv hn))

lemma Rule.eq_iff (r : Rule V D f) (hq : Off D q) : f p = q ↔ p-q ∈ V := by
  constructor
  · rintro rfl
    exact r.difference _
  intro h
  apply sub_eq_zero.mp
  exact r.zero (by simpa using V.sub_mem h (r.difference p)) ((r.cleared _).sub hq)

lemma Rule.fix (r : Rule V D f) (hp : Off D p) : f p = p :=
  (r.eq_iff hp).2 (by simp)

lemma Rule.invariant (r : Rule V D f) : f p = f q ↔ p-q ∈ V := by
  rw [r.eq_iff (r.cleared q)]
  constructor
  · intro h
    simpa using V.sub_mem h (r.difference q)
  intro h
  simpa using V.add_mem h (r.difference q)

lemma Rule.above {b i : ℕ} (r : Rule V D f) (hb : bounded V b) (hi : b < i)
    (x : ℝ[X]) : (f x).coeff i = x.coeff i := by
  have h := coeff_eq_zero_of_natDegree_lt ((hb _ (r.difference x)).trans_lt hi)
  rw [coeff_sub] at h
  exact (sub_eq_zero.mp h).symm

theorem Rule.extend {b d : ℕ} {g : ℝ[X]} (r : Rule V D f)
    (hb : bounded V b) (hd : b < d) (hdeg : g.natDegree = d) (hc : g.coeff d = 1) :
    Rule (augment V g) (insert d D) (fun p => f (trim d g p)) where
  difference p := by
    have ht : p - trim d g p ∈ augment V g := by
      rw [trim,sub_sub_cancel]
      exact (augment V g).smul_mem _ (new_mem _ _)
    simpa using (augment V g).add_mem ht (old_mem (r.difference (trim d g p)))
  cleared p := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hm
    · rw [r.above hb hd,trim,coeff_sub,smul_eq_C_mul,coeff_C_mul,hc,mul_one,sub_self]
    exact r.cleared _ _ hm
  shape p hv hn := by
    rw [Finset.mem_insert]
    rcases high_augment hb (by rw [hdeg]; exact hd) hv with h|h
    · exact Or.inr (r.shape _ h hn)
    exact Or.inl (h.trans hdeg)

def baseRows : Finset ℕ := {4,2,1,0}

theorem base_rule : Rule early baseRows clearEarly where
  difference := clearEarly_mem
  cleared p := by
    obtain ⟨h₄,h₂,h₁,h₀⟩ := clearEarly_cleared p
    simp only [Off,baseRows,Finset.mem_insert,Finset.mem_singleton]
    rintro i (rfl|rfl|rfl|rfl) <;> assumption
  shape p hp hn := by
    rw [← aligned_one] at hp
    obtain ⟨hd,h₃⟩ := aligned_iff.mp hp
    have hne : p.natDegree ≠ 3 := by
      intro he
      apply leadingCoeff_ne_zero.mpr hn
      rw [← coeff_natDegree,he]
      simpa only [mul_zero,zero_mul] using h₃
    simp only [baseRows,Finset.mem_insert,Finset.mem_singleton]
    omega

end

end StructureCompetition.IsolatedGaps
