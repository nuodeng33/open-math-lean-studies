module

public import RankCompetition.NR01.GaleTenSextet
public import RankCompetition.NR01.GaleTenSingleTest

/-!
# An explicit obstruction to pairing a center with its two neighbors
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.ThirtyNine

open Forty.Check Nine Verify CapGeometry
set_option maxHeartbeats 1500000

set_option maxHeartbeats 5000000 in
private theorem five_columns : (List.range 139).all (fun d =>
    (List.range 30).all fun i => mass (core d i) == 5) := by decide +kernel

private theorem five {d : ℕ} (hd : d < 139) (w : ℕ) :
    ∀ X ∈ maskSets d w, X.card = 5 := by
  intro X hx
  rw [maskSets,mem_union,mem_image,mem_image] at hx
  rcases hx with ⟨U,hu,rfl⟩|⟨R,hr,rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    have h := List.all_eq_true.mp (List.all_eq_true.mp five_columns d
      (List.mem_range.mpr hd)) i.val (List.mem_range.mpr i.isLt)
    rw [← mass_code,code_cast,← core_eq]
    exact beq_iff_eq.mp h
  rw [card_insert_of_notMem (last_out _),card_image_of_injective _ (Fin.castSucc_injective 9),
    (mem_rim.mp hr).1]

variable {A : Family} {x y z a b c t p q r s U : Face} {G : ℕ}

private theorem out_spec (h : outside (code x) (code y) (code z) (code a)) :
    a ∉ ({x,y,z} : Family) := by
  simp only [outside,Bool.and_eq_true,bne_iff_ne,ne_eq,code_inj.eq_iff] at h
  simp only [mem_insert,mem_singleton]
  tauto

private theorem alone (h : isolated (code x) (code y) (code z) (code a)) :
    ∀ T ∈ ({x,y,z} : Family), ¬adj a T := by
  simp only [isolated,Bool.and_eq_true,away_iff] at h
  intro T ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> tauto

private theorem single (h : contact (code x) (code y) (code z) (code a) (code t)) :
    t ∈ ({x,y,z} : Family) ∧ adj a t ∧ ∀ T ∈ ({x,y,z} : Family), adj a T → T = t := by
  simp only [contact,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,code_inj.eq_iff,
    Bool.not_eq_true',← Bool.not_eq_true,away_iff,not_not] at h
  refine ⟨?_,h.1.1.1.2,?_⟩
  · simp only [mem_insert,mem_singleton]
    tauto
  intro T ht
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> tauto

private theorem loose_spec (h : loose (code x) (code y) (code z) (code a)) :
    ¬ singular {x,y,z} a := by
  simp only [loose,Bool.and_eq_true,Bool.or_eq_true,away_iff] at h
  have atMostOne (T : Face) (hT : ∀ R ∈ ({x,y,z} : Family), adj a R → R = T) :
      ¬ singular {x,y,z} a := by
    have hs : (({x,y,z} : Family).filter (adj a)).card ≤ 1 := by
      apply card_le_one.mpr
      intro R hr S hs
      exact (hT R (mem_filter.mp hr).1 (mem_filter.mp hr).2).trans
        (hT S (mem_filter.mp hs).1 (mem_filter.mp hs).2).symm
    intro h'
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (Nat.le_trans h' hs)
  rcases h with (h|h)|h
  · apply atMostOne z
    intro R hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> tauto
  · apply atMostOne y
    intro R hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl <;> tauto
  apply atMostOne x
  intro R hr
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl <;> tauto

private theorem strikes (hn : Names G A) (hc : block A U = {a,b,c})
    (h : strike G (code x) (code y) (code z) (code t)
      (code a) (code b) (code c) (code p) (code q)) :
    ¬ partner A {x,y,z} U a b t := by
  simp only [strike,Bool.and_eq_true,beq_iff_eq,← diff_code,mass_code,
    code_inj.eq_iff,code_subset,away_iff] at h
  obtain ⟨⟨⟨hp,hq⟩,⟨⟨⟨hs,he⟩,hk⟩,ht⟩⟩,⟨⟨hne,hl⟩,hr⟩⟩ := h
  obtain ⟨k,hk'⟩ := card_eq_one.mp hs
  have h₁ := single_arrow hk'
  have h₂ := single_arrow (he.trans hk')
  have ha : a ∈ block A U := by rw [hc]; simp
  have hm : k ∈ a \ p := by rw [hk']; simp
  have htr : k ∈ transverse A U ∩ t := by
    refine mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).2 h₁.1,?_⟩,ht hm⟩
    intro R hR
    rw [hc,mem_insert,mem_insert,mem_singleton] at hR
    rcases hR with rfl|rfl|rfl
    · exact h₁.1
    · exact h₂.1
    exact hk hm
  intro h'
  rcases h' k htr p ((hn p).mp hp) q ((hn q).mp hq) h₁ h₂ with h'|h'|h'
  · exact hne h'
  · exact loose_spec hl h'
  exact loose_spec hr h'

private theorem failed (hn : Names G A) (hA : A.card = 42) (R : Rules39 A {x,y,z})
    (h : fails G (code x) (code y) (code z) (code a) (code b) (code c) (code t)
      (code p) (code q) (code r) (code s)) : False := by
  simp only [fails,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h₀,⟨⟨ha,hb⟩,hc⟩⟩,⟨⟨ht,hi⟩,hj⟩⟩,h₁⟩,h₂⟩ := h
  obtain ⟨hab,hac,hbc,hu,hC⟩ := simple_spec hn h₀
  obtain ⟨hm,had,honly⟩ := single ht
  let H := ({x,y,z} : Family)
  let W := a ∪ b ∪ c
  have hn' : H ⊆ A := R.sub
  have hcard : (block A W).card = 3 := by
    rw [hC,card_insert_of_notMem (by simp [hab,hac]),
      card_insert_of_notMem (by simp [hbc]),card_singleton]
  have hd : Disjoint H (block A W) := by
    rw [disjoint_left]
    intro X hX h'
    rw [hC,mem_insert,mem_insert,mem_singleton] at h'
    rcases h' with rfl|rfl|rfl
    · exact out_spec ha hX
    · exact out_spec hb hX
    exact out_spec hc hX
  have hmem : a ∈ block A W := by rw [hC]; simp
  have ht' : H ∩ near A W = {t} := by
    ext T
    rw [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hT,hN⟩
      obtain ⟨_,P,hP,hPT⟩ := mem_filter.mp hN
      rw [hC,mem_insert,mem_insert,mem_singleton] at hP
      rcases hP with rfl|rfl|rfl
      · exact honly T hT hPT
      · exact False.elim (alone hi T hT hPT)
      exact False.elim (alone hj T hT hPT)
    rintro rfl
    exact ⟨hm,mem_filter.mpr ⟨hn' hm,a,hmem,had⟩⟩
  obtain ⟨Y,hY,hne,hy⟩ := R.single hA W hu hcard hd t ht' a hmem had
  rw [hC,mem_insert,mem_insert,mem_singleton] at hY
  rcases hY with ha'|hb'|hc'
  · exact hne ha'.symm
  · subst Y
    exact strikes hn hC h₁ hy
  subst Y
  have hD : block A W = {a,c,b} := by rw [hC]; ext i; simp [or_comm]
  exact strikes hn hD h₂ hy

theorem no_single_key {d w v : ℕ} (hd : d < 139) (hw : w < 2^30)
    (hxy : code x < code y) (hyz : code y < code z)
    (R : Rules39 (maskSets d w) {x,y,z})
    (h : accepts (key d w (code x) (code y) (code z)) v) : False := by
  have hx : code x < 1024 := code_lt x
  have hy : code y < 1024 := code_lt y
  have hz : code z < 1024 := code_lt z
  let k := key d w (code x) (code y) (code z)
  have h₀ : k >>> 60 = d := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₁ : (k >>> 30) % 2^30 = w := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₂ : (k >>> 20) % 1024 = code x := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₃ : (k >>> 10) % 1024 = code y := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₄ : k % 1024 = code z := by unfold k key; omega
  change accepts k v = true at h
  simp only [accepts,h₀,h₁,h₂,h₃,h₄,← cell_code] at h
  have hxy' : x ≠ y := fun he => hxy.ne (congrArg Nine.code he)
  have hxz' : x ≠ z := fun he => (hxy.trans hyz).ne (congrArg Nine.code he)
  have hyz' : y ≠ z := fun he => hyz.ne (congrArg Nine.code he)
  have hA : (maskSets d w).card = 42 := by
    rw [← R.size,card_insert_of_notMem (by simp [hxy',hxz']),
      card_insert_of_notMem (by simp [hyz']),card_singleton]
  exact failed (cell_names (five hd w)) hA R h

end RankCompetition.NR01.Odd.Ten.ThirtyNine
