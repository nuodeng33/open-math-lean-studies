import KSFinalSfTest

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

variable {S T : Word} {t : Value a} {n m : ℕ}

theorem residue_total (a : ℕ) (S : Word) :
    residues a 1 S % 2^(a+2)=total a S % 2^(a+2) := by
  induction S using Multiset.induction_on with
  | empty => simp [residues,total]
  | @cons x S ih =>
    rw [← Multiset.singleton_add,residues_add]
    change ((residues a 1 (atom x)) + _) % _ = _
    have he : residues a 1 (atom x)=entry a x % 2^(a+2) := by simp [residues,atom]
    have hh : total a ({x}+S)=entry a x+total a S := by simp [total]
    rw [he,hh,Int.add_emod,Int.emod_emod,ih,← Int.add_emod]

theorem four_makes (hl : ∀ x∈S, live a x) (hn : S.card=4) (hh : allSigns a S) :
    Makes a S := by
  have he : (2:ℤ)^(a+2) ∣ total a S := by
    rw [Int.dvd_iff_emod_eq_zero,← residue_total,hh 1 (by decide),hn]
    apply Int.dvd_iff_emod_eq_zero.mp
    exact ⟨2,by rw [pow_succ (2:ℤ) (a+1)];norm_num;ring⟩
  exact (criterion hl (by rw [hn];decide) he).mp hh

/-- Each paid input may be any live length-four word passing the
    complete odd multiplier test. Auxiliary opposite pairs are free. -/
inductive Build (a : ℕ) : Word → ℕ → Prop
  | nil : Build a 0 0
  | duo {x : Letter} : live a x → Build a (pair x) 0
  | face {S : Word} : (∀ x∈S, live a x) → S.card=4 → allSigns a S → Build a S 1
  | add {S T : Word} {n m : ℕ} : Build a S n → Build a T m → Build a (S+T) (n+m)
  | erase {x : Letter} {S : Word} {n : ℕ} :
      live a x → Build a (S+pair x) n → Build a S n

theorem Build.makes (h : Build a S n) : Makes a S := by
  induction h with
  | nil => exact .nil
  | duo _ => exact .duo _
  | face hl hn hh => exact four_makes hl hn hh
  | add _ _ h1 h2 => exact .add h1 h2
  | erase _ _ ih => exact .cancel _ ih

theorem Build.lower (h : Build a S n) (ht : Test t) :
    |score t (signal a S)|≤n := by
  induction h with
  | nil => simp [signal_zero,score_zero]
  | duo _ => simp [signal_pair,score_zero]
  | face hl hn hh =>
    rw [Int.natCast_one]
    exact ht.quartet hl (four_makes hl hn hh) hn
  | add _ _ h1 h2 =>
    rw [signal_add,score_add,Int.natCast_add]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  | erase _ _ ih => rwa [signal_add,signal_pair,add_zero] at ih

end Surface
end
end KSFinal
