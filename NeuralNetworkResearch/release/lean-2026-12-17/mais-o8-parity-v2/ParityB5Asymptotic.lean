import ParityHistObstruction
import ParityHistCodes
import Mathlib.Order.LiminfLimsup

/-! Appendix B.5: let the total word length tend to infinity AFTER the
short-return cutoff is fixed. No step size is sent to zero. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι τ : Type} [Fintype ι] [Nonempty ι] [Fintype τ] [Nonempty τ]
variable {D : Dynamics ι} {P : Guard ι} {s : ℝ} {u : Row} {cut : τ → Row → Prop}

omit [Nonempty τ] in
private theorem marks_count {n k : ℕ} (hk : 0<k) (bad : Finset Row) (tag : Row → τ)
    (f : Fin n → Row) (U : Finset (Fin n))
    (h : ∀ i∈U, ∀ j∈U, i<j → f i ≠ f j ∧
      (j.val < i.val+k → tag (f i)=tag (f j) → f i ∈ bad)) :
    U.card ≤ bad.card + Fintype.card τ * (n/k+1) := by
  let g : Fin n → Row ⊕ (τ × ℕ) :=
    fun i => if f i ∈ bad then .inl (f i) else .inr (tag (f i),i.val/k)
  let T := bad.disjSum ((univ : Finset τ) ×ˢ range (n/k+1))
  have hT : T.card=bad.card+Fintype.card τ*(n/k+1) := by simp [T]
  have hg : Set.MapsTo g U T := by
    intro i _
    by_cases hi : f i ∈ bad
    · simp [g,T,hi]
    · have hlt : i.val / k < n / k + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le)
      simp [g,T,hi,hlt]
  have hinj : ∀ i∈U, ∀ j∈U, i<j → g i ≠ g j := by
    intro i hi j hj hij he
    obtain ⟨hne,hrep⟩ := h i hi j hj hij
    unfold g at he
    split_ifs at he with ha hb hb
    · exact hne (Sum.inl.inj he)
    · have hh := Sum.inr.inj he
      exact ha (hrep (same_block hk (congrArg Prod.snd hh)) (congrArg Prod.fst hh))
  rw [←hT]
  apply card_le_card_of_injOn g hg
  intro i hi j hj hij
  rcases lt_trichotomy i j with hl|he|hr
  · exact (hinj i hi j hj hl hij).elim
  · exact he
  · exact (hinj j hj i hi hr hij.symm).elim

theorem arbitrary_length_count {n k : ℕ} (hk : 0<k) (hl : LoopClaim D P s n)
    (hc : CutClaim D P s cut k)
    (hd : ∀ v a a', P a v → P a' v → a≠a' → ∃ l, cut l v)
    (hA : ∀ w∈pointWords D P n u, Arc D P s w (run D w u.1 u.2))
    {r : ℝ} (hr : 1≤r) :
    ((pointWords D P n u).card : ℝ) * r^n ≤
      r^(Fintype.card (cutKeys ι τ k) + Fintype.card τ * (n/k+1))*(r+Fintype.card ι)^n := by
  obtain ⟨p,tag,hp⟩ := prefer hl hd
  obtain ⟨bad,hcard,hbad⟩ := exceptional hc
  apply few_codes hr _ (encode D u p) (encode_injective D u p).injOn
  intro w hw
  apply le_trans _ (Nat.add_le_add_right hcard _)
  apply marks_count hk bad tag (pointAt D u w)
  intro i hi j hj hij
  have he (l) (hl : l ∈ marks (encode D u p w)) : w l ≠ p (pointAt D u w l) := by
    intro hel
    exact (mem_filter.mp hl).2 (if_pos hel)
  have h := hA w hw
  obtain ⟨hL,hi'⟩ := hp _ _ (h.1.2 i).1 (he i hi)
  have hj' := (hp _ _ (h.1.2 j).1 (he j hj)).2
  obtain ⟨m,hm,w',z',hm',hz,hs,he',hf⟩ := arc_sub h hij
  refine ⟨fun eq => hL ⟨m,hm,w',z',by omega,hz,hs,he'.trans eq.symm,hf⟩,?_⟩
  intro hshort htag
  change tag (pointAt D u w i) = tag (pointAt D u w j) at htag
  change z' 0 = pointAt D u w i at hs
  change z' (Fin.last m) = pointAt D u w j at he'
  have hb := hbad m hm (by omega) w' (tag (pointAt D u w i)) z' hz
    (by rw [hs]; exact hi') (by rw [he',htag]; exact hj')
  rwa [hs] at hb

variable {E : ℝ}
theorem eventual_exponential (hE : 1<E)
    (hl : ∀ n, LoopClaim D P s n)
    (hc : ∀ k, CutClaim D P s cut k)
    (hd : ∀ v a a', P a v → P a' v → a≠a' → ∃ l, cut l v)
    (hA : ∀ n, 0<n → ∀ u, ∀ w∈pointWords D P n u, Arc D P s w (run D w u.1 u.2)) :
    ∀ᶠ n : ℕ in atTop, ∀ u, ((pointWords D P n u).card : ℝ) ≤ E^n := by
  let A := Fintype.card ι
  let F := Fintype.card τ
  let r : ℝ := 1 + (A:ℝ)/(E-1)
  have hD : 0<E-1 := sub_pos.mpr hE
  have hr : 1≤r := le_add_of_nonneg_right (by positivity)
  let t := E*r/(r+A)
  have ht : 1<t := by
    unfold t
    rw [one_lt_div (by positivity)]
    have h₁ : r*(E-1)=E-1+A := by unfold r; field_simp
    linarith
  obtain ⟨k,hk⟩ : ∃ k : ℕ, r^F<t^k := pow_unbounded_of_one_lt _ ht
  have hk' : 0<k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hk
    exact not_lt.mpr (one_le_pow₀ hr) hk
  have ht' : 1<t^k/r^F := (one_lt_div (by positivity)).mpr hk
  let B := Fintype.card (cutKeys ι τ k)
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (r^(B+F)) ht'
  filter_upwards [eventually_ge_atTop (N*k),eventually_ge_atTop (1:ℕ)] with n hn hn₀ u
  have hN' : N≤n/k := (Nat.le_div_iff_mul_le hk').mpr hn
  have hh : r^(B+F) ≤ (t^k/r^F)^(n/k) :=
    hN.le.trans (pow_le_pow_right₀ ht'.le hN')
  have h₁ : r^(B+F*(n/k+1)) ≤ t^n := by
    rw [div_pow,le_div_iff₀ (by positivity),←pow_mul,←pow_mul,←pow_add] at hh
    rw [show B+F*(n/k+1)=B+F+F*(n/k) by rw [Nat.mul_add,Nat.mul_one]; omega]
    exact hh.trans (pow_le_pow_right₀ ht.le (Nat.mul_div_le n k))
  have h₂ : r^(B+F*(n/k+1))*(r+A)^n ≤ E^n*r^n := by
    unfold t at h₁
    rwa [div_pow,le_div_iff₀ (by positivity),mul_pow] at h₁
  exact le_of_mul_le_mul_right
    ((arbitrary_length_count hk' (hl n) (hc k) hd (hA n hn₀ u) hr).trans h₂) (by positivity)

def maxWords (D : Dynamics ι) (P : Guard ι) (n : ℕ) : ℝ :=
  sSup (Set.range fun u : Row => ((pointWords D P n u).card : ℝ))

theorem words_bdd (n : ℕ) :
    BddAbove (Set.range fun u : Row => ((pointWords D P n u).card : ℝ)) := by
  refine ⟨Fintype.card (Fin n → ι),?_⟩
  rintro _ ⟨u,rfl⟩
  change ((pointWords D P n u).card:ℝ) ≤ _
  exact_mod_cast Finset.card_le_univ (pointWords D P n u)

theorem maxWords_nonneg (n : ℕ) : 0 ≤ maxWords D P n :=
  (Nat.cast_nonneg _).trans (le_csSup (words_bdd (D:=D) (P:=P) n) ⟨0,rfl⟩)

theorem limsup_words
    (hl : ∀ n, LoopClaim D P s n)
    (hc : ∀ k, CutClaim D P s cut k)
    (hd : ∀ v a a', P a v → P a' v → a≠a' → ∃ l, cut l v)
    (hA : ∀ n, 0<n → ∀ u, ∀ w∈pointWords D P n u, Arc D P s w (run D w u.1 u.2)) :
    limsup (fun n : ℕ => maxWords D P n^(1/(n:ℝ))) atTop ≤ 1 := by
  apply le_of_forall_gt
  intro T hT
  obtain ⟨E,hE,hET⟩ := exists_between hT
  refine lt_of_le_of_lt (limsup_le_of_le ?_ ?_) hET
  · exact IsCoboundedUnder.of_frequently_ge (Frequently.of_forall (fun n => Real.rpow_nonneg (maxWords_nonneg n) _))
  filter_upwards [eventual_exponential hE hl hc hd hA,eventually_ge_atTop (1:ℕ)] with n hn hp
  have hh : (maxWords D P n : ℝ) ≤ E^n := by
    unfold maxWords
    exact csSup_le (Set.range_nonempty _) (fun _ ⟨v,hv⟩ => hv ▸ hn v)
  have hE0 : 0<E := zero_lt_one.trans hE
  have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have hex := Real.rpow_le_rpow (maxWords_nonneg n) hh (show 0≤1/(n:ℝ) by positivity)
  rwa [←Real.rpow_natCast,←Real.rpow_mul hE0.le,mul_one_div_cancel hn0,Real.rpow_one] at hex

#print axioms limsup_words
end MAIS.CoinLine.Parity.History
