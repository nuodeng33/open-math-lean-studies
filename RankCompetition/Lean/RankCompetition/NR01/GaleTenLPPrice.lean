module

public import RankCompetition.NR01.GaleTenLPData
public import RankCompetition.NR01.CapNames
public import RankCompetition.NR01.GaleTenMaskLogic

/-!
# An active obstruction puts a lower bound on the three hidden faces
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Nine (code test_code code_inj code_lt code_insert)
open Forty.Check (mass_code)
set_option maxHeartbeats 1000000

def Represents (f : ℕ → ℕ) (t : ℕ) (A : Family) : Prop :=
  ∀ X : Face, X.card = 5 → (hit t (f (code X)) ↔ X ∈ A)

def demand (q : Bool) : ℕ := if q then 2 else 1

variable {A H : Family} {U L X Y Z R : Face} {m t u l : ℕ} {f : ℕ → ℕ}

theorem price_le (u l x : ℕ) (q : Bool) : price u l x q ≤ 2 := by
  unfold price
  split
  · split <;> decide
  split <;> decide

private theorem face_price (hx : X ∈ block A U) (L : Face) (q : Bool) :
    price (code U) (code L) (code X) q = demand q := by
  rw [price,ite_eq_left (beq_iff_eq.mpr (code_subset.mpr (mem_filter.mp hx).2))]
  rfl

private theorem near_price (ha : Frame A) (hl : L ⊆ U) (hb : block A U = members U L)
    (hx : X ∈ near A U) (q : Bool) :
    1 ≤ price (code U) (code L) (code X) q := by
  by_cases hs : X ⊆ U
  · rw [face_price (mem_filter.mpr ⟨(mem_filter.mp hx).1,hs⟩)]
    cases q <;> decide
  obtain ⟨hx,h⟩ := mem_filter.mp hx
  obtain ⟨R,hr,had⟩ := h
  rw [hb] at hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  have h₄ : (U.erase i ∩ X).card = 4 := had
  have hin : U.erase i ∩ X ⊆ X ∩ U :=
    fun j hj => mem_inter.mpr ⟨(mem_inter.mp hj).2,(mem_erase.mp (mem_inter.mp hj).1).2⟩
  have he : U.erase i ∩ X = X ∩ U := by
    apply eq_of_subset_of_card_le hin
    by_contra! hc
    have heq : X ∩ U = X :=
      eq_of_subset_of_card_le inter_subset_left (by rw [ha.complete X hx]; omega)
    exact hs (inter_eq_left.mp heq)
  have hn : ¬ L ⊆ X := by
    intro h
    have ht := mem_inter.mpr ⟨h hi,hl hi⟩
    rw [← he] at ht
    exact (mem_erase.mp (mem_inter.mp ht).1).1 rfl
  rw [price,ite_eq_right (mt (beq_iff_eq.trans code_subset).mp hs)]
  have hc : (X ∩ U).card = 4 := he ▸ h₄
  rw [ite_eq_left]
  rw [Bool.and_eq_true,beq_iff_eq,← code_and,mass_code,bne_iff_ne]
  exact ⟨hc,mt code_subset.mp hn⟩

private theorem active_block (ha : Frame A) (hm : hit t m) (hf : Represents f t A)
    (hu : U.card = 6) (hl : L ⊆ U) (h : hit t (eventBits m f (code U) (code L))) :
    block A U = members U L := by
  rw [eventBits,pos_all hm] at h
  apply block_exact ha hl hu
  intro i hi
  have z := h i hi
  have sz : (U.erase i).card = 5 := by rw [card_erase_of_mem hi,hu]
  simp only [Nat.shiftLeft_eq,one_mul,← omit_at hi] at z
  by_cases hz : i ∈ L
  · rw [ite_eq_left ((test_code L i).mpr hz),hf _ sz] at z
    exact iff_of_true z hz
  rw [ite_eq_right (mt (test_code L i).mp hz),hit_minus hm,hf _ sz] at z
  exact iff_of_false z hz

private theorem flat_bit (ha : Frame A) (hm : hit t m) (hf : Represents f t A)
    (hl : L ⊆ U) (hb : block A U = members U L) (hne : (block A U).Nonempty)
    {k : Label} (hk : k ∈ transverse A U) (h : flat A U k) :
    hit t (jointExit m f (code U) (code L) k.val) := by
  obtain ⟨e,he,hz⟩ := flat_exit ha hk hne h
  rw [jointExit,← code_all,← code_remove,pos_any]
  refine ⟨e,mem_sdiff.mpr ⟨mem_univ _,he⟩,(pos_all hm).mpr ?_⟩
  intro i hi
  have hv : U.erase i ∈ block A U := by
    rw [hb]
    exact mem_image_of_mem (fun i => U.erase i) hi
  have hkx := (mem_filter.mp hk).2 _ hv
  simp only [Nat.shiftLeft_eq,one_mul]
  rw [← omit_at (hl hi),← omit_at hkx,Nat.or_comm,← code_insert]
  exact (hf _ (ha.complete _ (hz _ hv))).mpr (hz _ hv)

private theorem need_triangle (ha : Frame A) (hm : hit t m) (hf : Represents f t A)
    (hh : Rules39 A H) (hu : U.card = 6) (hl : L ⊆ U) (hb : block A U = members U L)
    (hc : (block A U).card = 3)
    (hn : ¬hit t (twice (keys (minus (code U) (code L))) (jointExit m f (code U) (code L)))) :
    ∃ X ∈ H, 1 ≤ price (code U) (code L) (code X) false := by
  by_contra hx
  have hdis : Disjoint H (near A U) :=
    disjoint_left.mpr fun X hX h => hx ⟨X,hX,near_price ha hl hb h false⟩
  apply hn
  rw [← code_remove,← common hb]
  apply hit_twice
  refine (hh.complete U hu hc hdis).trans (card_le_card fun k hk => ?_)
  obtain ⟨hi,hk⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨hi,flat_bit ha hm hf hl hb (card_pos.mp (by omega)) hi hk⟩

private theorem need_quad (ha : Frame A) (hA : A.card = 42)
    (hh : Rules39 A {X,Y,Z}) (hu : U.card = 6) (hl : L ⊆ U)
    (hb : block A U = members U L) (hc : (block A U).card = 4) :
    2 ≤ price (code U) (code L) (code X) true + price (code U) (code L) (code Y) true +
      price (code U) (code L) (code Z) true := by
  by_cases hd : Disjoint ({X,Y,Z} : Family) (block A U)
  · obtain ⟨R,hR,S,hS,ne⟩ := one_lt_card.mp (hh.tetra U hu hc hd (.inl hA))
    obtain ⟨hr,hR⟩ := mem_inter.mp hR
    obtain ⟨hs,hS⟩ := mem_inter.mp hS
    have h1 := near_price ha hl hb hR true
    have h2 := near_price ha hl hb hS true
    simp only [mem_insert,mem_singleton] at hr hs
    rcases hr with h|h|h <;> subst R <;> rcases hs with h|h|h <;> subst S <;>
      first | contradiction | omega
  obtain ⟨R,hr,hR⟩ := not_disjoint_iff.mp hd
  have h := face_price hR L true
  change price _ _ _ _ = 2 at h
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with he|he|he <;> subst R <;> omega

theorem charged (ha : Frame A) (hA : A.card = 42) (hh : Rules39 A {X,Y,Z})
    (hm : hit t m) (hf : Represents f t A) (h : hit t (fires m f u l)) :
    let q := (keys l).length == 4
    demand q ≤ price u l (code X) q + price u l (code Y) q + price u l (code Z) q := by
  rw [fires] at h
  split at h
  · rename_i he
    obtain ⟨hs,hsize⟩ := Bool.and_eq_true_iff.mp he
    obtain ⟨eu,el,hu,hl⟩ := shapes hs
    let U := decode u
    let L := decode l
    rw [← eu,← el] at h ⊢
    have ht : (keys (code L)).length = L.card := by rw [keys_length,decode_code]
    have hsize' : L.card = 3 ∨ L.card = 4 := by
      simpa only [Bool.or_eq_true,beq_iff_eq,keys_length] using hsize
    rcases hsize' with hc|hc
    · have hn : (keys (code L)).length ≠ 4 := by omega
      rw [ite_eq_right (mt beq_iff_eq.mp hn),Forty.Check.hit_diff] at h
      have hz := active_block ha hm hf hu hl h.1
      have hcard : (block A U).card = 3 := by rw [hz,members_card hl,hc]
      obtain ⟨R,hr,hR⟩ := need_triangle ha hm hf hh hu hl hz hcard h.2
      change demand _ ≤ _ + _ + _
      rw [ht,hc]
      change 1 ≤ price _ _ _ false + price _ _ _ false + price _ _ _ false
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with he|he|he <;> subst R <;> omega
    have heq : (keys (code L)).length = 4 := ht.trans hc
    rw [ite_eq_left (beq_iff_eq.mpr heq)] at h
    have hz := active_block ha hm hf hu hl h
    have hcard : (block A U).card = 4 := by rw [hz,members_card hl,hc]
    change demand _ ≤ _ + _ + _
    rw [heq]
    exact need_quad ha hA hh hu hl hz hcard
  exact (unhit_zero h).elim

end RankCompetition.NR01.Odd.Ten.Verify.Triples
