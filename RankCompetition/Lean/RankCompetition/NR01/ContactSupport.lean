module

public import RankCompetition.NR01.ContactTen

/-! A test on supports alone. On at least 4n−126 rows in one orientation
of a width-ten factorization, a closed shared cell must pass the local
test even after requiring persistence of private cells at a boundary. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Module
open scoped Classical

namespace RankCompetition.NR01.ContactTrace

open RankCompetition.NR01.Odd Odd.Cubic Odd.Slice

variable {n : ℕ} [NeZero n] (F : Data n 10) {i s t : Fin n} {k : Fin 10} {d : Bool}

omit [NeZero n] in
theorem tight_iff (hl : live F i t k) :
    privateAt F i k t ↔ F.U i k * F.V t k = slack n i t := by
  refine ⟨tight F,fun he => ⟨hl,?_⟩⟩
  intro l hh
  by_contra hne
  have heq : ∑ u ∈ univ.erase k, F.U i u * F.V t u = 0 := by
    have hx := F.prod i t
    rw [← add_sum_erase _ _ (mem_univ k),he] at hx
    linarith
  exact (mul_pos hh.1 hh.2).ne ((sum_eq_zero_iff_of_nonneg
    (fun u (_ : u ∈ univ.erase k) => mul_nonneg (F.left i u) (F.right t u))).mp
      heq l (mem_erase.mpr ⟨hne,mem_univ _⟩)).symm

theorem pressure_forward (h₀ : F.U s k = 0) :
    pressure F (go s d) k = F.U (go (go s d) d) k - radius n * F.U (go s d) k := by
  cases d <;> simp [go,pressure,radius,h₀]

theorem grid_forward (s t : Fin n) (d : Bool) :
    slack n s t + slack n (go (go s d) d) t =
      mass n + radius n * slack n (go s d) t := by
  have he := trace_slack (go s d-1) t
  rw [sub_add_cancel] at he
  cases d
  · simp only [go,Bool.false_eq_true,ite_false,sub_add_cancel] at he ⊢
    unfold mass radius
    linarith
  simp only [go,ite_true,add_sub_cancel_right] at he ⊢
  unfold mass radius
  linarith

/-- A private cell in a positive-pressure label either persists across
a support boundary or gives an open ratio there. -/
theorem persistent (hn : 7 ≤ n) (hq : go s d ∈ quiet F.U)
    (hp : 0 < pressure F (go s d) k) (h₀ : F.U s k = 0)
    (ht : privateAt F (go s d) k t) :
    privateAt F (go (go s d) d) k t ∧ slack n s t = 0 ∧
      slack n (go s d) t = mass n := by
  rw [pressure_forward F h₀] at hp
  have hl := sub_pos.mp hp
  have hu : (radius n+1) * F.U (go s d) k ≤ F.U (go (go s d) d) k := by
    by_contra! h
    have hm : (s,d) ∈ requests F.U :=
      mem_filter.mpr ⟨mem_univ _,k,h₀,ht.1.1,hl,h⟩
    exact mem_compl.mp hq (mem_image.mpr ⟨(s,d),hm,rfl⟩)
  have hb : live F (go (go s d) d) t k :=
    ⟨lt_of_le_of_lt (mul_nonneg (zero_le_one.trans (radius_ge hn)) ht.1.1.le) hl,ht.1.2⟩
  have hx := mul_le_mul_of_nonneg_right hu ht.1.2.le
  rw [mul_assoc,tight F ht] at hx
  have hs := grid_forward s t d
  have ha := below F (go (go s d) d) t k
  have hmin : mass n ≤ slack n (go s d) t := by
    by_contra! he
    exact (positive F ht.1).ne' (small_zero F.size he)
  have h₁ := (upper n F.size).nonneg s t
  rw [tight_iff F hb]
  constructor
  · linarith
  constructor <;> linarith

def eligible (F : Data n 10) (i j : Fin n) (k : Fin 10) :=
  live F i j k ∧
  (∀ x y, privateAt F i k x → privateAt F i k y → x = y) ∧
  (∀ t, privateAt F i k t → slack n i t < slack n i j) ∧
  ∀ s d, go s d = i → F.U s k = 0 → ∀ t, privateAt F i k t →
    privateAt F (go i d) k t ∧ slack n s t = 0 ∧ slack n i t = mass n

def passes (F : Data n 10) (i : Fin n) : Prop :=
  ∀ j, Closed F i j → ∀ k l, live F i j k → live F i j l → k ≠ l →
    ∃ u, eligible F i j u

theorem quiet_passes (hn : 7 ≤ n) (hq : i ∈ quiet F.U) : passes F i := by
  intro j hc k l hk hl hne
  obtain ⟨u,hu,hp,he,hs⟩ := smaller F hc hk hl hne
  refine ⟨u,hu,he,hs,?_⟩
  intro s d h h₀ t ht
  subst i
  exact persistent F hn hq hp h₀ ht

theorem necessary_rows (hn : 33 ≤ n) (hf : Factors (slack n) 10) :
    ∃ G : Data n 10, 4*n ≤ 126 + (univ.filter (passes G)).card := by
  obtain ⟨G,_,hg⟩ := necessary hn hf
  exact ⟨G,hg.trans (Nat.add_le_add_left (card_le_card (fun i hi =>
    mem_filter.mpr ⟨mem_univ _,quiet_passes G (by omega) hi⟩)) _)⟩

theorem six_rows (hf : Factors (slack 33) 10) :
    ∃ G : Data 33 10, 6 ≤ (univ.filter (passes G)).card := by
  obtain ⟨G,hg⟩ := necessary_rows le_rfl hf
  exact ⟨G,by omega⟩

theorem four_rows {p : Pair n 10} (hn : 33 ≤ n) (hd : Module.finrank ℝ p.dir ≤ 4) :
    ∃ G : Data n 10, G.U = rows p ∧ 4*n ≤ 105 + (univ.filter (passes G)).card := by
  let G : Data n 10 := ⟨by omega,rows p,p.H,row_nonnegative p,p.h_nn,
    fun a i => (product_rev p a i).symm⟩
  have hr : (requests G.U).card + 3*n ≤ 105 := request_four p hn hd
  have he : ((requests G.U).image (fun a => go a.1 a.2)).card ≤
      (requests G.U).card := card_image_le
  have hq : (quiet G.U).card ≤ (univ.filter (passes G)).card :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,quiet_passes G (by omega) hi⟩)
  rw [quiet,card_compl,Fintype.card_fin] at hq
  exact ⟨G,rfl,by omega⟩

end RankCompetition.NR01.ContactTrace
