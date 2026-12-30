import KSFinalHlShape

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

def goal (a : ℕ) (S : Word) (n : ℕ) : Ask a :=
  fun t => score t (signal a S)=(n:ℤ)

variable {P Q : Ask a} {S T : Word} {n m : ℕ}

theorem Locked.change (h : Locked P) (he : ∀ t, Test t → (P t ↔ Q t)) : Locked Q := by
  intro t ht hv he'
  apply (he t ht).mp
  apply h t ht
  · exact fun i b hi => hv i b (fun u hu hp => hi u hu ((he u hu).mpr hp))
  exact fun i k b hik hk => he' i k b hik (fun u hu hp => hk u hu ((he u hu).mpr hp))

theorem Locked.both (h : Locked P) (g : Locked Q) : Locked (fun t => P t ∧ Q t) := by
  intro t ht hv he
  exact ⟨h t ht (fun i b hi => hv i b (fun u hu hp => hi u hu hp.1))
      (fun i k b hik hk => he i k b hik (fun u hu hp => hk u hu hp.1)),
    g t ht (fun i b hi => hv i b (fun u hu hp => hi u hu hp.2))
      (fun i k b hik hk => he i k b hik (fun u hu hp => hk u hu hp.2))⟩

theorem one_lock (i : Key a) (b : Bool) : Locked (Single i b) :=
  fun _ _ hv _ => hv i b (fun _ _ he => he)

theorem link_lock {i k : Key a} (b : Bool) (h : Up i k) : Locked (Link i k b) :=
  fun _ _ _ he => he i k b h (fun _ _ hx => hx)

theorem mul_sign (b : Bool) (x : ℤ) : x=multiplier b ↔ x*multiplier b=1 := by
  cases b <;> simp [multiplier]
  omega

theorem face_lock (hl : ∀ x∈S, live a x) (hn : S.card=4) (h : allSigns a S)
    (hh : ∃ t, Test t ∧ goal a S 1 t) : Locked (goal a S 1) := by
  obtain ⟨t,ht,hg⟩ := hh
  rw [goal,Int.natCast_one] at hg
  rcases shape hl hn h ⟨t,ht,hg⟩ with ⟨i,b,he⟩|⟨i,k,b,hu,he⟩
  · refine (one_lock i b).change ?_
    intro u _
    rw [goal,he,unit_score,Int.natCast_one,Single,mul_sign]
  refine (link_lock b hu).change ?_
  intro u _
  rw [goal,he,score_add,unit_score,unit_score,Int.natCast_one,Link,← add_mul,mul_sign]

theorem add_goal (h : Build a S n) (g : Build a T m) (t : Value a) (ht : Test t) :
    goal a (S+T) (n+m) t ↔ goal a S n t ∧ goal a T m t := by
  have hs := (le_abs_self _).trans (h.lower ht)
  have hg := (le_abs_self _).trans (g.lower ht)
  simp only [goal,signal_add,score_add,Int.natCast_add]
  omega

end Helly
end
end KSFinal
