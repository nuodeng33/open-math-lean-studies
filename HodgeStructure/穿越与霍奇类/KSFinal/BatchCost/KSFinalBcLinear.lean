import KSFinalBcSignal

namespace KSFinal
noncomputable section
namespace BatchCost
open AdditiveCost Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a : ℕ} {ι : Type}

variable {S : ι→Word} {b : ι→ℝ}

def quoted (a : ℕ) (S : ι→Word) (b : ι→ℝ) :=
  ∃ p : Word →+ ℝ, (∀ U m,Build a U m → p U≤(m:ℝ)) ∧ ∀ i,b i≤p (S i)

def compared (a : ℕ) (S : ι→Word) (b : ι→ℝ) :=
  ∀ I : Multiset ι, ∀ n, Build a (merge S I) n → returns b I≤(n:ℝ)

theorem charge_ok (h : quoted a S b) : compared a S b := by
  obtain ⟨p,hp,hi⟩ := h
  intro I n hn
  apply le_trans _ (hp _ _ hn)
  clear hn
  induction I using Multiset.induction_on with
  | empty => simp [merge,returns]
  | @cons i I ih =>
    rw [← Multiset.singleton_add,returns_add,merge_add,map_add]
    exact add_le_add (by simpa [merge,returns] using hi i) ih

theorem geometric (h : ∀ i,∃ n,Build a (S i) n) :
    compared a S b ↔ sound (realizes a) (fun i => signal a (S i)) b := by
  constructor
  · intro hc I c hu
    obtain ⟨n,hn⟩ := merge_build S h I
    rw [← merge_signal] at hu
    obtain ⟨m,hm,rfl⟩ := (realize_word hn c).mp hu
    exact hc I m hm
  intro hh I n hn
  exact hh I n ⟨_,n,hn,merge_signal S a I,rfl⟩

theorem dual (h : ∀ i,∃ n,Build a (S i) n) :
    quoted a S b ↔ funded (realizes a) (fun i => signal a (S i)) b := by
  constructor
  · intro hp
    exact (certificate (whole a)).mpr ((geometric h).mp (charge_ok hp))
  rintro ⟨p,hp,hq⟩
  refine ⟨p.comp (mapSignal a),?_,hq⟩
  exact fun U m hU => hp (signal a U) m ⟨U,m,hU,rfl,rfl⟩

theorem all_batches (h : ∀ i,∃ n,Build a (S i) n) : quoted a S b ↔ compared a S b :=
  (dual h).trans ((certificate (whole a)).trans (geometric h).symm)

end BatchCost
end
end KSFinal
