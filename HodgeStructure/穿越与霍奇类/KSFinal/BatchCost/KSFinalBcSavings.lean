import KSFinalBcLinear

namespace KSFinal
noncomputable section
namespace BatchCost
open AdditiveCost Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a : ℕ} {ι : Type}

variable {S : ι→Word} {b : ι→ℝ}

def near (a : ℕ) (S : ι→Word) (b : ι→ℝ) (ε : ℝ) :=
  ∃ p : Word →+ ℝ, (∀ U m,Build a U m → p U≤(m:ℝ)) ∧ ∀ i,b i≤p (S i)+ε

def savings (a : ℕ) (S : ι→Word) (b : ι→ℝ) :=
  {v : ℝ | ∃ I : Multiset ι, 0<I.card ∧ ∃ n,Build a (merge S I) n ∧
    v=(returns b I-n)/I.card}

theorem near_iff (h : ∀ i,∃ n,Build a (S i) n) (ε : ℝ) :
    near a S b ε ↔ supports (realizes a) (fun i => signal a (S i)) b ε := by
  simpa only [near,supports,quoted,funded,sub_le_iff_le_add] using
    dual (b:=fun i => b i-ε) h

theorem savings_eq (h : ∀ i,∃ n,Build a (S i) n) :
    savings a S b=rates (realizes a) (fun i => signal a (S i)) b := by
  ext v
  constructor
  · rintro ⟨I,hI,n,hn,rfl⟩
    exact ⟨I,hI,(n:ℝ),⟨_,n,hn,merge_signal S a I,rfl⟩,rfl⟩
  rintro ⟨I,hI,c,hc,rfl⟩
  obtain ⟨n,hn⟩ := merge_build S h I
  rw [← merge_signal] at hc
  obtain ⟨m,hm,rfl⟩ := (realize_word hn c).mp hc
  exact ⟨I,hI,m,hm,rfl⟩

/-- Uniform lower-bound loss equals the supremum of actual savings per
    request over finite batches with repetitions and all valid assemblies. -/
theorem least_slack [Nonempty ι] (h : ∀ i,∃ n,Build a (S i) n) {K : ℝ}
    (hk : ∀ i,b i≤K) :
    IsLeast {ε | near a S b ε} (sSup (savings a S b)) := by
  rw [savings_eq h]
  simp only [near_iff h]
  exact auto_optimum _ b (whole a) (nonnegative a) hk

theorem compare_loss (h : ∀ i,∃ n,Build a (S i) n) (ε : ℝ) :
    near a S b ε ↔ ∀ I : Multiset ι, ∀ n, Build a (merge S I) n →
      returns b I-n≤I.card*ε := by
  have he : near a S b ε ↔ quoted a S (fun i => b i-ε) := by
    simp only [near,quoted,sub_le_iff_le_add]
  rw [he,all_batches h,compared]
  refine forall_congr' fun I => forall_congr' fun n => forall_congr' fun _ => ?_
  rw [shifted]
  constructor <;> intro hh <;> linarith

end BatchCost
end
end KSFinal
