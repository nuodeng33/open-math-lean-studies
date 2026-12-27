module

public import RankCompetition.NR01.GaleTenWider
public import RankCompetition.NR01.GaleTenSmall

/-!
# Exact neighborhoods for the enlarged list at order forty
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Forty.Wide

open Nine Check

variable {A H : Family} {U a b c d e x y : Face} {u : Face → Fin 40}

private theorem clean (h : block A U = {a,b,c}) (ha : ¬ Close H a)
    (hb : ¬ Close H b) (hc : ¬ Close H c) : Disjoint H (near A U) := by
  rw [disjoint_left]
  intro X hx hX
  obtain ⟨_,Y,hy,had⟩ := mem_filter.mp hX
  rw [h,mem_insert,mem_insert,mem_singleton] at hy
  rcases hy with rfl|rfl|rfl
  · exact ha ⟨X,hx,had⟩
  · exact hb ⟨X,hx,had⟩
  exact hc ⟨X,hx,had⟩

private theorem no_overlap {G : ℕ} (hn : Names G A) (E : Evidence A {x,y} u)
    (h : overlap G (code x) (code y) (code a) (code b) (code c) (code d) (code e)) :
    False := by
  simp only [overlap,Bool.and_eq_true,bne_iff_ne,ne_eq,← union_code,code_inj.eq_iff,
    clear_iff] at h
  obtain ⟨⟨⟨h₁,h₂⟩,hne⟩,⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩⟩ := h
  obtain ⟨hab,hac,hbc,hu,hU⟩ := simple_spec hn h₁
  obtain ⟨had,hae,hde,hv,hV⟩ := simple_spec hn h₂
  have h₃ : (block A (a ∪ b ∪ c)).card = 3 := by
    rw [hU,card_insert_of_notMem (by simp [hab,hac]),
      card_insert_of_notMem (by simp [hbc]),card_singleton]
  have h₄ : (block A (a ∪ d ∪ e)).card = 3 := by
    rw [hV,card_insert_of_notMem (by simp [had,hae]),
      card_insert_of_notMem (by simp [hde]),card_singleton]
  have hg := E.apart _ _ hu hv hne h₃ h₄ (clean hU ha hb hc) (clean hV ha hd he)
  rw [hU,hV,disjoint_left] at hg
  exact hg (mem_insert_self a _) (mem_insert_self a _)

theorem no_key {p w v : ℕ} (hw : w < 2^30) (E : Evidence (maskSets p w) {x,y} u)
    (h : accepts (key p w (code x) (code y)) v) : False := by
  have hx : code x < 1024 := code_lt x
  have hy : code y < 1024 := code_lt y
  let k := key p w (code x) (code y)
  have hp : k >>> 50 = p := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₀ : (k >>> 20) % 2^30 = w := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₁ : (k >>> 10) % 1024 = code x := by rw [Nat.shiftRight_eq_div_pow]; unfold k key; omega
  have h₂ : k % 1024 = code y := by unfold k key; omega
  change accepts k v = true at h
  simp only [accepts,hp,h₀,h₁,h₂,← cell_code] at h
  split at h
  · exact small40 h E
  exact no_overlap (cell_names E.pure) E h

end RankCompetition.NR01.Odd.Ten.Forty.Wide

namespace RankCompetition.NR01.Odd.Ten.Forty

theorem wide40 {d S : ℕ} {X Y : Finset (Fin 10)} {u : Face → Fin 40}
    (h : WideListed d S (Nine.code X) (Nine.code Y)) :
    ¬ Evidence (maskSets d S) {X,Y} u := by
  intro E
  simp only [WideListed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨⟨_,hS⟩,_⟩,_⟩,he⟩ := h
  let k := key d S (Nine.code X) (Nine.code Y)
  obtain ⟨a,ha⟩ := Wide.replayed (Wide.slot k) (Nat.zero_le _) (Nat.mod_lt _ (by decide))
  change Wide.entry (Wide.slot k) = k at he
  rw [he] at ha
  exact Wide.no_key hS E ha

end RankCompetition.NR01.Odd.Ten.Forty
