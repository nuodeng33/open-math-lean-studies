module

public import LogRank.RootTableSize

/-! One panel excludes all subsequent contractions meeting the moment and exact-readout constraints. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

variable [Nonempty X] {m : ℕ}

theorem Candidate.rigid (h : Candidate f u t z T) (ht : 0 < t)
    (hdiff : high f m t ≤ high f u t + t * log 2)
    {J : Type} [Fintype J] {w : Matrix Y J ℝ} (hw : Realizes f m w T) :
    value z T / (2*2) < value w T := by
  have hh := (highest hw h.inhabited ht.le)
  have he := h.close
  have hz := zero_lt_one.trans_le (h.valid.low h.inhabited)
  have hp := zero_lt_one.trans_le (hw.low h.inhabited)
  rw [score] at hh he
  apply (Real.log_lt_log_iff (by positivity) hp).mp
  rw [Real.log_div hz.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num)]
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [hh,he,hdiff]

variable {L : Type} [Fintype L] [Nonempty L] [Fintype U] [Fintype V] [Fintype J]

theorem Candidate.blocks (h : Candidate f u t z T) (ht : 0 < t)
    (hdiff : high f m t ≤ high f u t + t * log 2) (hq : 6*(1+(n:ℝ)) ≤ ε*t)
    {P : L → Matrix I U ℝ} {Q : L → Matrix I V ℝ} {D : Matrix I J ℝ}
    {S₀ : L → Finset Y} (hd : linked D P) (hw : Realizes f m (move z T D) T) :
    ¬ Test z T n ε (1/2) P Q S₀ s c := by
  intro hq'
  have hh := follow h.stable ht h.valid.pos hq hq'
  rw [← move_level hd] at hh
  linarith only [hh,h.rigid ht hdiff hw,h.valid.low h.inhabited]

theorem Candidate.barrier (h : Candidate f u t z T) (ht : 0 < t)
    (hdiff : high f m t ≤ high f u t + t * log 2)
    (hq : 6*(1+(n:ℝ)) ≤ ε*t)
    {P : L → Matrix I U ℝ} {Q : L → Matrix I V ℝ} {D : Matrix I J ℝ}
    (hd : linked D P) (hw : Realizes f m (move z T D) T)
    (hs : 0 < s) (hb : s*(∑ i, RootPrice.roots (StatePick.view z T) i) ≤ value z T ∨
      s*mean (fun x => RootPrice.first (RootPrice.roots (StatePick.view z T)) (P x)) ≤ value z T)
    (hc : 0 ≤ c) (he : 3*ε*(1+c) ≤ (1/2:ℝ)^6)
    (hm : ∀ i, mean (fun x => Q x i ⬝ᵥ Q x i) ≤ 1)
    (hp : mean (fun x => ∑ v, ∑ u, (RootPrice.diagProbe
      (RootPrice.roots (StatePick.view z T)) (Q x) u v)^2) ≤ c * value z T)
    (ho : ∀ x, RootPrice.Weaker (P x) (Q x)) :
    ∃ x, ∀ S ⊆ T, S.Nonempty → T.card ≤ 2^n*S.card →
      ∀ v, ε * value z T < Moment.avg S (pays z T (P x) s v) := by
  by_contra! hn
  choose S h₀ h₁ h₂ v hv using hn
  exact h.blocks ht hdiff hq (S₀ := S) hd hw
    ⟨⟨hs,hb⟩,hc,hm,hp,ho,fun x => ⟨h₀ x,h₁ x,h₂ x⟩,fun x => ⟨v x,hv x⟩,by norm_num,he⟩

end LogRank.RootTable
