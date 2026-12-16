import ParityHistCodes
/-! Finite B.5 coding. The key for a recorded exception is either a
short-return point or the current k-block paired with a cut. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset Filter
open scoped Classical Topology
variable {ι : Type} [Fintype ι] {n k N J : ℕ} {E r : ℝ}

variable {τ : Type} [Fintype τ] {D : Dynamics ι} {P : Guard ι}

def pointAt (D : Dynamics ι) (u : Row) (w : Fin n → ι) (i : Fin n) :=
  run D w u.1 u.2 i.castSucc

def encode (D : Dynamics ι) (u : Row) (p : Row → ι)
    (w : Fin n → ι) (i : Fin n) :=
  if w i = p (pointAt D u w i) then none else some (w i)

theorem encode_injective (D : Dynamics ι) (u : Row) (p : Row → ι) :
    Function.Injective (encode (n:=n) D u p) := by
  intro w w' h
  have letters (i : Fin n) (h' : pointAt D u w i = pointAt D u w' i) : w i=w' i := by
    have ht := congrFun h i
    unfold encode at ht
    rw [h'] at ht
    split_ifs at ht with ha hb hb
    · exact ha.trans hb.symm
    · exact Option.some.inj ht
  have he (i : Fin (n+1)) : run D w u.1 u.2 i = run D w' u.1 u.2 i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => rw [run_succ,run_succ,letters i ih,ih]
  exact funext fun i => letters i (he _)

theorem same_block {a b k : ℕ} (h : 0<k) (he : a/k = b/k) : b<a+k := by
  have h₁ := Nat.lt_mul_div_succ b h
  rw [← he,Nat.mul_add,Nat.mul_one] at h₁
  exact h₁.trans_le (Nat.add_le_add_right (Nat.mul_div_le a k) k)

def Keyed (D : Dynamics ι) (P : Guard ι) (u : Row) (J k N : ℕ) (τ : Type) :=
  ∃ (bad : Finset Row) (p : Row → ι) (tag : Row → τ), bad.card ≤ J ∧
    ∀ w ∈ pointWords D P (k*N) u, ∀ i j : Fin (k*N), i < j →
    w i ≠ p (pointAt D u w i) → w j ≠ p (pointAt D u w j) →
      pointAt D u w i ≠ pointAt D u w j ∧
      (j.val < i.val+k → tag (pointAt D u w i)=tag (pointAt D u w j) → pointAt D u w i ∈ bad)

theorem marked_injection (hk : 0<k) (bad : Finset Row) (tag : Row → τ)
    (f : Fin (k*N) → Row) (U : Finset (Fin (k*N)))
    (h : ∀ i∈U, ∀ j∈U, i<j → f i ≠ f j ∧
      (j.val < i.val+k → tag (f i)=tag (f j) → f i ∈ bad)) :
    U.card ≤ bad.card + Fintype.card τ * N := by
  let g : Fin (k*N) → Row ⊕ (τ × ℕ) :=
    fun i => if f i ∈ bad then .inl (f i) else .inr (tag (f i),i.val/k)
  let T := bad.disjSum ((univ : Finset τ) ×ˢ range N)
  have hT : T.card=bad.card+Fintype.card τ*N := by simp [T]
  have hg : Set.MapsTo g U T := by
    intro i _
    change g i∈T
    by_cases hi : f i ∈ bad
    · simp [g,T,hi]
    · have hlt := (Nat.div_lt_iff_lt_mul hk).mpr (show i.val<N*k from i.isLt.trans_eq (Nat.mul_comm k N))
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

theorem keyed_count {u : Row} (hk : 0<k) (h : Keyed D P u J k N τ) (hr : 1≤r) :
    ((pointWords D P (k*N) u).card : ℝ) * r^(k*N) ≤
      r^(J + Fintype.card τ * N) * (r+Fintype.card ι)^(k*N) := by
  obtain ⟨bad,p,tag,hcard,h⟩ := h
  apply few_codes hr _ (encode D u p) (encode_injective D u p).injOn
  intro w hw
  apply le_trans _ (Nat.add_le_add_right hcard _)
  apply marked_injection hk bad tag (pointAt D u w)
  intro i hi j hj hij
  have he (l) (hl : l ∈ marks (encode D u p w)) : w l ≠ p (pointAt D u w l) := by
    intro hel
    exact (mem_filter.mp hl).2 (if_pos hel)
  exact h w hw i j hij (he i hi) (he j hj)

#print axioms keyed_count

end MAIS.CoinLine.Parity.History
