module

public import FixedXC.WideLabel
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi

/-! A linear number of candidate bands suffices. Within a block, avoid one
maximizer for each pair of coordinates. Pigeonhole the resulting patterns
of left and right comparisons, leaving a buffer in the required direction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Power

variable {t n k r : ℕ} {K : ℝ}

def bandCount (r t : ℕ) := (2^(r*r) * t) * (r*r+1)

private def place (i : Fin n) (a : Fin t) : Fin (n*t) :=
  ⟨i.val*t + a.val,Bands.slot i.isLt a.isLt⟩

private theorem place_mono (i : Fin n) : StrictMono (place (t := t) i) :=
  fun _ _ h => Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h _)

private theorem place_gap {i j : Fin n} (h : i < j) (a b : Fin t) :
    place i a < place j b :=
  Fin.mk_lt_mk.mpr ((Bands.slot h a.isLt).trans_le (Nat.le_add_right _ b.val))

private theorem avoid_maxima (hk : k ≤ r)
    (d : Fin (r*r+1) → Fin k → Fin k → ℝ) :
    ∃ (a : Fin (r*r+1)) (b : Fin k → Fin k → Fin (r*r+1)),
      ∀ p q, a ≠ b p q ∧ d a p q ≤ d (b p q) p q := by
  choose b _ hb using fun p q =>
    Finset.univ.exists_max_image (fun i => d i p q) Finset.univ_nonempty
  let S := Finset.univ.image (fun pq : Fin k × Fin k => b pq.1 pq.2)
  have hs : S.card ≤ r*r := Finset.card_image_le.trans
    (by simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin] using Nat.mul_le_mul hk hk)
  have h : ∃ a, a ∉ S := by
    by_contra! hall
    have hup : Finset.univ ⊆ S := fun a _ => hall a
    have he := (Finset.card_le_card hup).trans hs
    rw [Finset.card_univ,Fintype.card_fin] at he
    omega
  obtain ⟨a,ha⟩ := h
  exact ⟨a,b,fun p q => ⟨fun he => ha (Finset.mem_image.mpr
    ⟨(p,q),Finset.mem_univ _,he.symm⟩),hb p q a (Finset.mem_univ _)⟩⟩

private theorem adjacent_slots (t : ℕ) (hk : k ≤ r)
    (d : Fin (bandCount r t) → Fin k → Fin k → ℝ) :
    ∃ e : Fin t ↪o Fin (bandCount r t), ∀ p q,
      (∀ i j, i < j → ∃ u, e i < u ∧ u < e j ∧ d (e i) p q ≤ d u p q) ∨
      (∀ i j, i < j → ∃ u, e i < u ∧ u < e j ∧ d (e j) p q ≤ d u p q) := by
  classical
  let N := 2^(r*r) * t
  choose a b hab using fun i : Fin N => avoid_maxima hk (fun z => d (place i z))
  let C (i : Fin N) (p q : Fin k) := decide (a i < b i p q)
  have nh : Fintype.card (Fin k → Fin k → Bool) * t ≤ Fintype.card (Fin N) := by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,← pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hk hk))
  obtain ⟨y,hy⟩ := Fintype.exists_le_card_fiber_of_mul_le_card C nh
  let S := Finset.univ.filter (fun i => C i = y)
  let f : Fin t ↪o Fin N := (Fin.castLEOrderEmb hy).trans (S.orderEmbOfFin rfl)
  have hf (i) : C (f i) = y :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl (Fin.castLE hy i))).2
  let E (i : Fin t) : Fin (bandCount r t) := place (f i) (a (f i))
  have he : StrictMono E := fun _ _ h => place_gap (f.strictMono h) _ _
  refine ⟨OrderEmbedding.ofStrictMono E he,fun p q => ?_⟩
  by_cases h : y p q = true
  · left
    intro i j hij
    have h' : a (f i) < b (f i) p q := by
      have he' : C (f i) p q = true := by rw [hf,h]
      simpa [C] using he'
    exact ⟨place (f i) (b (f i) p q),place_mono _ h',
      place_gap (f.strictMono hij) _ _,(hab (f i) p q).2⟩
  · right
    intro i j hij
    have h' : b (f j) p q < a (f j) :=
      lt_of_le_of_ne (le_of_not_gt (fun ha => h (by
        rw [← hf j]
        simp [C,ha]))) (hab (f j) p q).1.symm
    exact ⟨place (f j) (b (f j) p q),place_gap (f.strictMono hij) _ _,
      place_mono _ h',(hab (f j) p q).2⟩

private lemma bridge {L R : Fin n → ℝ}
    (hK : 1 < K) (hL : ∀ i, 0 < L i) (hR : ∀ i, 0 < R i)
    (hgap : ∀ i j, i < j → K*K*R i ≤ L j)
    {i u j : Fin n} (hi : i < u) (hj : u < j) :
    K*K*R i * (R u / L u) ≤ L j := by
  have ht := one_le_mul_of_one_le_of_one_le hK.le hK.le
  calc
    _ ≤ L u * (R u / L u) := mul_le_mul_of_nonneg_right
      (hgap i u hi) (div_pos (hR _) (hL _)).le
    _ = R u := by have := hL u; field_simp
    _ ≤ K*K*R u := le_mul_of_one_le_left (hR u).le ht
    _ ≤ _ := hgap u j hj

theorem select_buffered (t : ℕ) (hk : k ≤ r) (hK : 1 < K)
    (U V : Fin (bandCount r t) → Row k)
    (hu : ∀ i a, 0 < U i a) (hv : ∀ i a, 0 < V i a)
    (hg : ∀ p q : Fin k, p < q → ∀ i j, i < j →
      K*K*(V i q / V i p) ≤ U j q / U j p) :
    ∃ b : Fin t ↪o Fin (bandCount r t), ∀ p q : Fin k, p < q →
      Buffered K (fun i => U (b i) q / U (b i) p) (fun i => V (b i) q / V (b i) p) := by
  let d i p q := (V i q / V i p) / (U i q / U i p)
  obtain ⟨b,hb⟩ := adjacent_slots t hk d
  refine ⟨b,fun p q hpq => ?_⟩
  let L i := U i q / U i p
  let R i := V i q / V i p
  have hl (i) : 0 < L i := div_pos (hu _ _) (hu _ _)
  have hr (i) : 0 < R i := div_pos (hv _ _) (hv _ _)
  have pos (i) := (mul_pos (mul_pos (zero_lt_one.trans hK) (zero_lt_one.trans hK)) (hr i)).le
  rcases hb p q with up | down
  · left
    intro i j hij
    obtain ⟨u,hi,hj,h⟩ := up i j hij
    change K*K*(R (b i) * R (b i) / L (b i)) ≤ L (b j)
    calc
      _ = K*K*R (b i) * (R (b i) / L (b i)) := by ring
      _ ≤ K*K*R (b i) * (R u / L u) := mul_le_mul_of_nonneg_left h (pos _)
      _ ≤ _ := bridge hK hl hr (hg p q hpq) hi hj
  · right
    intro i j hij
    obtain ⟨u,hi,hj,h⟩ := down i j hij
    change K*K*R (b i) ≤ L (b j) * L (b j) / R (b j)
    have hv' : K*K*R (b i) * (R (b j) / L (b j)) ≤ L (b j) :=
      le_trans (mul_le_mul_of_nonneg_left h (pos _)) (bridge hK hl hr (hg p q hpq) hi hj)
    have hp := hl (b j)
    have hq := hr (b j)
    field_simp at hv' ⊢
    linarith only [hv']

end FixedXC.Power
