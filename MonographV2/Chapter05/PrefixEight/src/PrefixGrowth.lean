import PrefixActualTrace

/-! Growth of every actual proper prefix. The price of a space is its
transcendence degree over the fixed ground field. The final factor count
and square-growth estimates are the original Khan estimates with this
accounting and an arbitrary common lower degree L. -/

open MultiplicationBudget
open Polynomial MultiplicationBudget.BudgetAsymptotics.Circuit
open MultiplicationBudget.ReverseBounds MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom

variable {D : Finset ℕ} {h n k m L r a b e z x : ℕ}

def Fits (m L k e : ℕ) (D : Finset ℕ) : Prop :=
  ∀ x ∈ D, x^2 * 2^(L+e) ≤ L^2 * 2^((m-1)^2+2*k)

lemma CutTrack.erase_cut (tr : CutTrack h D k e) : ∃ c ≤ e, Track D k c := by
  induction tr with
  | start => exact ⟨0,le_rfl,.start⟩
  | @step D k e a b z _ ok _ ih =>
    obtain ⟨c,hc,t⟩ := ih
    exact ⟨_,Nat.add_le_add_right (hc.trans (paid_ge h k e)) _,t.step ok⟩

lemma CutTrack.saved (tr : CutTrack h D k e) (hk : 3 ≤ k) : 2 ≤ e := by
  obtain ⟨c,hc,t⟩ := tr.erase_cut
  obtain ⟨u,hu,he⟩ := square_floor t hk
  have lt : 2^(2*k+2) ≤ 2^(2*k+c) := calc
    _ ≤ u^2*2^c := he
    _ ≤ (2^k)^2*2^c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (t.degree hu) 2)
    _ = _ := by rw [← pow_mul,mul_comm k,← pow_add]
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp lt
  omega

lemma CutTrack.after_paid (tr : CutTrack h D k e) (hk : 5 ≤ k) : 12-h ≤ e := by
  induction tr with
  | start => omega
  | @step D k e a b z _ _ _ ih =>
    have paid0 := paid_ge h k e
    by_cases he : k = 4
    · rw [paid,ite_eq_left he];omega
    have := ih (by omega)
    omega

lemma Fits.back (tr : CutTrack h D k e) (ok : Choice D a b z)
    (H : Fits m L (k+1) (paid h k e+fee D k a b z) (insert z D)) :
    Fits m L k e D := by
  obtain ⟨_,_,t⟩ := tr.erase_cut
  intro x hx
  let y := max x z
  have hy : y ∈ insert z D := by
    rcases max_choice x z with he|he
    · rw [show y=x from he];exact Finset.mem_insert_of_mem hx
    rw [show y=z from he];exact Finset.mem_insert_self ..
  have hi := step_square t ok hx (le_max_left x z) (le_max_right x z)
  have ht := H _ hy
  apply le_of_mul_le_mul_left _ (by decide : 0 < (4:ℕ))
  calc
    _ = 4*x^2*2^(L+e) := by ring
    _ ≤ y^2*2^(fee D k a b z)*2^(L+e) := Nat.mul_le_mul_right _ hi
    _ = y^2*2^(L+(e+fee D k a b z)) := by simp only [pow_add];ring
    _ ≤ y^2*2^(L+(paid h k e+fee D k a b z)) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by have := paid_ge h k e;omega))
    _ ≤ _ := ht
    _ = _ := by rw [Nat.mul_add,pow_add _ ((m-1)^2),pow_add _ (2*k),pow_add _ ((m-1)^2)];ring

noncomputable section
variable {F K : Type} [Field F] [Field K] [CharZero K] [Algebra ℚ F] [Algebra F K] [IsScalarTower ℚ F K]
variable {V : Space K} {s : Finset K} {p f g : K[X]}

theorem last_transcendence {q₀ : ℕ} (hq₀ : trRank (F:=F) s ≤ (q₀:ℕ∞))
    (h : Defined (generated s) V) (piv : Pivots V D)
    (unit : (1:K[X]) ∈ V) (hf : Clean V f) (hg : g ∈ V) (hp : p ∈ adjoin V (f*g))
    (hd : p.natDegree = r)
    (hi : AlgebraicIndependent F (fun j : Fin (r+1) => p.coeff j.val)) :
    r+1 ≤ q₀ + (lower D f.natDegree).card + (D.card-1) +
      (bottom D f.natDegree r).card := by
  classical
  obtain ⟨v,hv,q,hq,rfl,hz⟩ := absorb_first unit hf hg hp
  let A := (lower D f.natDegree).image f.coeff
  let B := (D.erase f.natDegree).image v.coeff
  let C := (bottom D f.natDegree r).image q.coeff
  let t := s ∪ A ∪ B ∪ C
  have hs : s ⊆ t := Finset.Subset.trans
    (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) Finset.subset_union_left
  have ht := h.mono (generated_mono hs)
  have fp := hf.known ht piv fun _ hj => in_generated (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f.coeff hj))))
  have vp : Over (generated t) v := by
    apply ht.known piv hv
    intro j hj _
    by_cases he : j = f.natDegree
    · rw [he,hz]
      exact (generated t).zero_mem
    exact in_generated (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem v.coeff (Finset.mem_erase.mpr ⟨he,hj⟩))))
  have qp := last_factor ht piv hq fp hf.normal.ne_zero vp hd.le fun j hj le =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem q.coeff
      (Finset.mem_filter.mpr ⟨hj,le⟩)))
  have xp : Over (generated t) (v+f*q) := by
    intro j
    rw [coeff_add]
    exact (generated t).add_mem (vp j) (fp.mul qp j)
  have bound := trRank_readout (F:=F) hi fun i => xp i.val
  have bc : B.card ≤ D.card - 1 := Finset.card_image_le.trans_eq
    (Finset.card_erase_of_mem (piv.mem hf.mem hf.normal.ne_zero))
  have ax := trRank_add_new (F:=F) hq₀ (show A.card ≤ (lower D f.natDegree).card from Finset.card_image_le)
  have bx := trRank_add_new (F:=F) ax bc
  have cx := trRank_add_new (F:=F) bx (show C.card ≤ (bottom D f.natDegree r).card from Finset.card_image_le)
  exact_mod_cast bound.trans cx

lemma last_major (rec : PrefixRecorded F h V D n e s) (unit : (1:K[X]) ∈ V) (hf : Clean V f)
    (hg : Clean V g) (hp : p ∈ adjoin V (f*g)) (out : p ∉ V) (hd : p.natDegree = r)
    (hi : AlgebraicIndependent F (fun j : Fin (r+1) => p.coeff j.val))
    (big : n^2+n ≤ r+e) : f.natDegree ≤ r ∧
      r+e+rank D f.natDegree+rank D (r-f.natDegree) ≤ n^2+2*n+2 := by
  obtain ⟨q,hq,hpay⟩ := rec.cost
  have cnt := last_transcendence hq rec.field rec.piv unit hf hg.mem hp hd hi
  rw [rec.track.card] at cnt
  have card := lower_card rec.track.card rec.track.fixed.1 (rec.piv.mem hf.mem hf.normal.ne_zero) hf.positive
  rcases le_or_gt f.natDegree r with le|lt
  · have eq : bottom D f.natDegree r = firstRows D (r-f.natDegree) := by
      ext x
      simp only [bottom,firstRows,Finset.mem_filter]
      apply and_congr_right'
      omega
    rw [eq] at cnt
    have sp := rank_split D (r-f.natDegree)
    rw [rec.track.card] at sp
    exact ⟨le,by omega⟩
  have he : bottom D f.natDegree r = ∅ := by
    ext x
    simp only [bottom,Finset.mem_filter,Finset.notMem_empty,iff_false]
    omega
  rw [he,Finset.card_empty] at cnt
  have hit := overshoot rec.piv hf hg hp out hd (by omega)
  have high := rank_lt (Nat.lt_add_of_pos_right hg.positive) hit
  omega

end

lemma last_fits (tr : CutTrack h D n e) (ha : a ≤ r)
    (cost : r+e+rank D a+rank D (r-a) ≤ n^2+2*n+2)
    (hn : 3 ≤ n) (hL : 8 ≤ L) (hr : L ≤ r) : Fits (n+1) L n e D := by
  obtain ⟨_,_,t⟩ := tr.erase_cut
  obtain ⟨x,y,hx,_⟩ := t.good hn (by omega : 8 ≤ r)
  have h1 := hx.strict
  have h2 := hx.twice
  have h3 := hx.small
  intro u hu
  have hs := spread t (r:=r) (x:=x) (by omega) hx.max _ hu
  have he := Nat.pow_le_pow_left hs 2
  rw [mul_pow,← pow_mul] at he
  have upper : u^2 * 2^(r+e) ≤ x^2 * 2^(r+e+rank D r*2) := by
    rw [pow_add 2 (r+e)]
    refine (Nat.mul_le_mul_right (2^(r+e)) he).trans_eq ?_
    ring
  obtain ⟨_,q,v⟩ := hx.extras ha
  have exactU : u^2 * 2^(r+e) ≤ r^2 * 2^(n^2+2*n) := by
    apply upper.trans
    by_cases hw : r < x+y
    · have := v hw
      exact Nat.mul_le_mul (Nat.pow_le_pow_left h3 2) (Nat.pow_le_pow_right (by decide) (by omega))
    by_cases hd : r < 2*x
    · have := q hd
      have h4 : 3*x ≤ 2*r := by omega
      have h5 : 2*x^2 ≤ r^2 := by nlinarith only [Nat.pow_le_pow_left h4 2,Nat.zero_le (x^2)]
      calc
        _ ≤ x^2 * 2^(n^2+2*n+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ = 2*x^2 * 2^(n^2+2*n) := by rw [pow_succ];ring
        _ ≤ _ := Nat.mul_le_mul_right _ h5
    calc
      _ ≤ x^2 * 2^(n^2+2*n+2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      _ = (2*x)^2 * 2^(n^2+2*n) := by rw [pow_add 2 (n^2+2*n)];ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (not_lt.mp hd) 2)
  have ht := quadratic_price (by omega : 3 ≤ L) (r-L)
  rw [Nat.add_sub_of_le hr] at ht
  rw [show n+1-1=n by omega]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < 2^(r-L))
  calc
    _ = u^2 * 2^(r+e) := by rw [Nat.mul_assoc,← pow_add,show L+e+(r-L)=r+e by omega]
    _ ≤ _ := exactU
    _ ≤ (L^2*2^(r-L))*2^(n^2+2*n) := Nat.mul_le_mul_right _ ht
    _ = _ := by ring

end MF25.PrefixFreedom
