module

public import LogRank.RiverFit

/-! Hard restrictions with simultaneous lower bounds for approximation by all admissible tensor orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.River

open Finset Real
open scoped Classical
open Matrix Moment Angle Compression Equinox
variable {X Y H J Z W : Type} [Fintype H] [Fintype J] [Fintype Z] [Fintype W]
  {f : X → Y → Bool} {U : Finset X} {T : Finset Y}
  {x : X → H → ℝ} {y : Y → H → ℝ} {L c a b ε η : ℝ}
  {m n k r : ℕ}


open LogRankConjecture

theorem hard [Fintype X] [Fintype Y] {d a b p : ℕ}
    (hf : (commMatrix f).rank ≤ r) (hd : 1 ≤ d)
    (hl : 2 ≤ L) (ha : L*height r ≤ a) (hp : SignTest.total (2*d) 0 r ≤ p)
    (hc : Equinox.cost r (a+b) p < detCommComplexity f) :
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (_ : Nonempty I) (_ : Nonempty J)
      (l : I ↪ X) (e : J ↪ Y) (U : Finset I) (T : Finset J)
      (n : ℕ) (x : I → Fin n → ℝ) (y : J → Fin n → ℝ),
      let g := fun i j => f (l i) (e j)
      (commMatrix g).rank ≤ r ∧ Tied g L U T x y ∧ n ≤ r+1 ∧
      (d:ℝ) < Equinox.norm g U T ∧
      Resistant (Subtable.cut g U T) b p ∧
      ∀ m : ℕ, needed r d m ≤ L → Robust g U T x y d m := by
  obtain ⟨I,J,fi,fj,ni,nj,l,e,hg,hh⟩ := Equinox.restrict hf hc
  obtain ⟨U,T,n,x',y',hs,hn,_⟩ := ranked (by linarith only [hl] : 0 < L) hg
  obtain ⟨hU,hT⟩ := selected_sides hs.peak hg ha
  have hr := hh.pull hU hT
  have hv := amplitude hg hs hl (hp.trans_lt hr.full)
  exact ⟨I,J,fi,fj,ni,nj,l,e,U,T,n,x',y',hg,hs,hn,hv,hr,
    fun _ hm => robust hg hs hd hl hm hv.le⟩

end LogRank.River
