import CycleCapacity

open Finset
open scoped Classical
noncomputable section
namespace SpectralMenu

namespace Renewal

open PowerSeries Block

variable {r m n d b N j : ℕ}

variable {e : ℕ} {A : Type} (F : A → Modes r)

/-- One optimal profile for the last slot of a block suffices for all
earlier slots in that block, at slack e. Repeat by the spectral period. -/
theorem periodic_upper (hr : 2 ≤ r) (hm : r ≤ m) (a : A)
    (ha : Returns (F a) r) (hj : 0 < j) (hn : min N r ≤ j*(e+1)) (b : ℕ) :
    Covers (slack F m e b N) j := by
  have h (t : ℕ) : ∃ x : Profile r, Wins (F a) x (b+t*(e+1)+e) :=
    (exists_winner (F a) hr _).exists
  choose x hx using h
  let p (t : ℕ) : A × Profile r := (a,x t)
  refine ⟨(range j).image p,(nonempty_range_iff.mpr hj.ne').image _,
    card_image_le.trans (card_range _).le,?_⟩
  intro i
  let l := i.val % r
  have hl : l < min N r :=
    lt_min (lt_of_le_of_lt (Nat.mod_le _ _) i.isLt) (Nat.mod_lt _ (by omega))
  let t := l/(e+1)
  have ht : t < j := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (hl.trans_le hn)
  refine ⟨p t,mem_image_of_mem _ (mem_range.mpr ht),?_⟩
  rw [slack_iff F hr hm]
  have hp (k : ℕ) : Wins (F a) (x t) (b+t*(e+1)+e+r*k) := by
    induction k with
    | zero => simpa using hx t
    | succ k ih =>
      rw [Nat.mul_succ r k,← Nat.add_assoc]
      exact (wins_again (F a) hr (x t) ih r).mpr ha
  have h₁ : t*(e+1) ≤ l := Nat.div_mul_le_self _ _
  have h₂ : l < (t+1)*(e+1) := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  rw [Nat.succ_mul] at h₂
  have hh : l+r*(i.val/r)=i.val := Nat.mod_add_div i.val r
  exact leftward _ _ (hp (i.val/r)) (by omega) (by omega)

theorem periodic_cover (hr : 2 ≤ r) (hm : r ≤ m) (a : A)
    (ha : Returns (F a) r) (b N j e : ℕ) (hj : 0 < j) :
    Covers (slack F m e b N) j ↔ min N r ≤ j*(e+1) :=
  ⟨short_lower F hr hm,fun h => periodic_upper F hr hm a ha hj h b⟩

/-- No topological restrictions on the parameter are imposed except
the continuity of each nonzero frequency. -/
theorem continuous_score [Nonempty A] [TopologicalSpace A]
    (cont : ∀ i, Continuous (fun a => (F a).a i)) (hr : 2 ≤ r) (hm : r ≤ m)
    (b N e j : ℕ) (hN : 0 < N) (hj : 0 < j) {C : Prop} [Decidable C]
    (hc : Covers (slack F m e b N) j ↔ C) :
    Intrinsic (slack F m e b N) j (if C then 0 else 1) := by
  refine intrinsic_of_iff _ hN hj ?_ hc
  intro i
  have h (k : ℕ) : Continuous (fun x : A × Profile r => read (F x.1) x.2 k) := by
    unfold read
    exact continuous_finsetSum _ fun t _ =>
      ((continuous_apply t).comp (continuous_subtypeVal.comp continuous_snd)).mul
        (((cont t).comp continuous_fst).pow k)
  have he : {x | slack F m e b N x i} =
      ⋂ k : ℕ, ⋂ (_ : e < k), ⋂ (_ : k < r),
        {x : A × Profile r | read (F x.1) x.2 (b+i.val+k) = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_iInter,slack_iff F hr hm,Ends]
  rw [he]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (h _) continuous_const

end Renewal
end SpectralMenu
end
