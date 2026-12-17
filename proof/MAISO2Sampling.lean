module

public import MAISO2Plan

@[expose] public section

/-! One coordinate at a time: a second-moment potential proves a finite
uniform query cost. These constants are for the limit theorem, not the
paper's later logarithmic rates. All risks are actual binary tree payoffs. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

def clip (a : ℝ) : Coin :=
  ⟨max 0 (min 1 a),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clip_dist (a : ℝ) (x : Coin) : dist (clip a) x ≤ |a-x.val| := by
  change dist (max 0 (min 1 a)) x.val ≤ _
  rw [Real.dist_eq]
  rw [abs_le]
  obtain ⟨hx,hy⟩ := x.property
  constructor <;>
    simp only [max_def,min_def] <;> split_ifs <;>
    linarith [le_abs_self (a-x.val),neg_le_abs (a-x.val)]

def estimate (ζ N j : ℝ) := clip ((j-N*ζ)/(N*(1-2*ζ)))

theorem estimate_dist {ζ N d j : ℝ} (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hN : 0 < N)
    (q : Q) (π : Policy Q) (h : |j-N*freqAt ζ π q| < (N*(1-2*ζ))*d) :
    dist (estimate ζ N j) (π q) < d := by
  have hb : 0 < N*(1-2*ζ) := mul_pos hN (by linarith [hz.2])
  refine lt_of_le_of_lt (clip_dist _ _) ?_
  rw [div_sub' hb.ne',abs_div,abs_of_pos hb,div_lt_iff₀ hb,mul_comm d]
  rwa [show j - N*ζ - N*(1-2*ζ)*(π q:ℝ) = j-N*freqAt ζ π q by unfold freqAt; ring]

def penalty (N A p j k : ℝ) := ((j+k*p-N*p)^2 + k) / A^2

theorem penalty_step {A : ℝ} (ha : 0 < A) (N j k p B : ℝ) :
    (1-p)*(B+penalty N A p j k)+p*(B+penalty N A p (j+1) k)
      ≤ B+penalty N A p j (k+1) := by
  unfold penalty
  field_simp
  nlinarith [sq_nonneg (p-1/2)]

abbrev Premise (Q : Type) (K : G → Type) := Policy Q → ∀ i, Table (K i) → Prop

def guarantees (P : Premise Q K) (ζ : ℝ) (N : ℕ) (B : ℝ) :=
  ∃ g : Payoff Q K, Plan Q K ζ N g ∧ ∀ π i x, P π i x → g π i x ≤ B

variable {ζ d B : ℝ} {M : ℕ}
omit [Fintype G] in
theorem repeat_test (q : Q) (P : Premise Q K) (hz : ζ ∈ Ico (0:ℝ) (1/2))
    (hd : 0 < d) (hB : 0 ≤ B)
    (h : ∀ z : Coin, guarantees (fun π i x => P π i x ∧ dist z (π q) < d) ζ M B)
    (N : ℕ) (hN : 0 < (N:ℝ)) :
    guarantees P ζ (M+N) (B + (N:ℝ) / ((N:ℝ)*(1-2*ζ)*d)^2) := by
  let A := (N:ℝ)*(1-2*ζ)*d
  have hA : 0 < A := mul_pos (mul_pos hN (by linarith [hz.2])) hd
  have aux (k : ℕ) (j : ℝ) :
      ∃ g : Payoff Q K, Plan Q K ζ (M+k) g ∧ ∀ π i x, P π i x →
        g π i x ≤ B + penalty N A (freqAt ζ π q) j k := by
    induction k generalizing j with
    | zero =>
      obtain ⟨g,hg,hg'⟩ := h (estimate ζ N j)
      refine ⟨g,hg,?_⟩
      intro π i x hp
      simp only [Nat.cast_zero,penalty,zero_mul,add_zero]
      by_cases he : |j-(N:ℝ)*freqAt ζ π q| < A
      · exact (hg' π i x ⟨hp,estimate_dist hz hN q π he⟩).trans
          (le_add_of_nonneg_right (by positivity))
      · have ha : A^2 ≤ (j-(N:ℝ)*freqAt ζ π q)^2 := by
          simpa [sq_abs] using pow_le_pow_left₀ hA.le (not_lt.mp he) 2
        exact (hg.bounds hz π i x).2.trans
          (le_add_of_nonneg_of_le hB ((one_le_div (by positivity : 0 < A^2)).mpr ha))
    | succ k ih =>
      obtain ⟨u,hu,hu'⟩ := ih j
      obtain ⟨v,hv,hv'⟩ := ih (j+1)
      refine ⟨_,Plan.ask q hu hv,?_⟩
      intro π i x hp
      obtain ⟨hl,hr⟩ := freq_unit hz π q
      rw [Nat.cast_succ]
      exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (hu' π i x hp) (sub_nonneg.mpr hr))
        (mul_le_mul_of_nonneg_left (hv' π i x hp) hl)) (penalty_step hA _ _ _ _ _)
  obtain ⟨g,hg,hg'⟩ := aux N 0
  exact ⟨g,hg,fun π i x hp => by simpa [penalty,A] using hg' π i x hp⟩

#print axioms repeat_test

end
end MAIS.O2.Radius
