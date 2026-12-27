module

public import RankCompetition.NR01.GaleTenLPRead
public import RankCompetition.NR01.GaleTenLPBoxes

/-!
# Elimination of all three-element hidden families in one roster row
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Odd.Ten.Verify.Triples

open Nine (code code_inj)
open Forty.Check (hit_or cells cell_names)
set_option maxHeartbeats 1200000

variable {p w : ℕ} {r : Trial} {X Y Z : Face} {H : Family}

private theorem direct_inequality (ha : Frame (maskSets p w)) (hA : (maskSets p w).card = 42)
    (hh : Rules39 (maskSets p w) {X,Y,Z}) {e : ℕ} (he : directHit (cells p w) e) :
    required e ≤ points e (code X) + points e (code Y) + points e (code Z) := by
  have hf : Represents (lookup (cells p w)) 0 (maskSets p w) := by
    intro T _
    rw [← cell_names ha.complete T]
    simp only [lookup,hit]
    cases (cells p w).testBit (code T) <;> decide
  exact charged ha hA hh (by rfl : hit 0 1) hf (u:=e%1024) (l:=e >>> 10) he

private theorem indexed {ns : List ℕ} (ha : Frame (maskSets p w))
    (hn : ns.length ≤ 42) (he : cells p w &&& packedNames ns = cells p w)
    (hx : X ∈ maskSets p w) : ∃ i < 42, ns[i]? = some (code X) := by
  have hz := (cell_names ha.complete X).mpr hx
  rw [← he,hit_both] at hz
  obtain ⟨i,hi,hx⟩ := List.mem_iff_getElem.mp (packed_iff.mp hz.2)
  exact ⟨i,hi.trans_le hn,by rw [List.getElem?_eq_getElem hi,hx]⟩

private theorem different {ns : List ℕ} {i j : ℕ}
    (hx : ns[i]? = some (code X)) (hy : ns[j]? = some (code Y)) (hne : X ≠ Y) : i ≠ j := by
  rintro rfl
  exact hne (code_inj (Option.some.inj (hx.symm.trans hy)))

private theorem row_false (ha : Frame (maskSets p w)) (hA : (maskSets p w).card = 42)
    (hg : grid p w r)
    (hh : Rules39 (maskSets p w) {X,Y,Z})
    (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z)
    (hpos : points r.initial (code X) ≠ 0) : False := by
  simp only [grid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hg
  obtain ⟨⟨⟨hn,hem⟩,hes⟩,hgrid⟩ := hg
  obtain ⟨i,hi,hx⟩ := indexed ha hn hem (hh.sub (by simp : X ∈ ({X,Y,Z} : Family)))
  obtain ⟨j,hj,hy⟩ := indexed ha hn hem (hh.sub (by simp : Y ∈ ({X,Y,Z} : Family)))
  obtain ⟨k,hk,hz⟩ := indexed ha hn hem (hh.sub (by simp : Z ∈ ({X,Y,Z} : Family)))
  have hm : i ∈ (List.range 42).filter (fun i => !(gate r.ns r.initial).far.testBit i) := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr hi,?_⟩
    have h₀ : (gate r.ns r.initial).far.testBit i = false :=
      Bool.eq_false_iff.mpr (mt (gate_far hx).mp hpos)
    rw [h₀]
    rfl
  have ht := List.all_eq_true.mp hgrid i hm
  have hp := avoided hj hk (different hx hy hxy) (different hx hz hxz) (different hy hz hyz)
  rw [← beq_iff_eq.mp ht,hit_both,hit_or] at hp
  rcases hp.1 with hw|hw
  · obtain ⟨g,hg,hitg⟩ := hit_any.mp hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hg
    exact unshaded hj hk hx hy hz
      (direct_inequality ha hA hh (List.all_eq_true.mp hes e he)) hitg
  obtain ⟨z,_,hz'⟩ := hit_any.mp hw
  exact no_ticket hA hh hj hk hx hy hz z hz'

theorem grid_excludes (ha : Frame (maskSets p w)) (hA : (maskSets p w).card = 42)
    (hg : grid p w r) (hh : Rules39 (maskSets p w) {X,Y,Z})
    (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z) : False := by
  have he : directHit (cells p w) r.initial := by
    have h := hg
    simp only [grid,Bool.and_eq_true] at h
    exact List.all_eq_true.mp h.1.2 _ List.mem_cons_self
  have hc := direct_inequality ha hA hh he
  have hr : 1 ≤ required r.initial := by rw [required]; split <;> decide
  by_cases hx : points r.initial (code X) ≠ 0
  · exact row_false ha hA hg hh hxy hxz hyz hx
  by_cases hy : points r.initial (code Y) ≠ 0
  · have ht : Rules39 (maskSets p w) {Y,X,Z} := by rwa [insert_comm Y X]
    exact row_false ha hA hg ht hxy.symm hyz hxz hy
  have hz : points r.initial (code Z) ≠ 0 := by omega
  have heq : ({X,Y,Z} : Family) = {Z,X,Y} := by ext i; simp;tauto
  rw [heq] at hh
  exact row_false ha hA hg hh hxz.symm hyz.symm hxy hz

theorem complete_excludes (hp : Completed p) (hw : w ∈ candidates p 42)
    (hA : (maskSets p w).card = 42) (ha : Frame (maskSets p w)) (hh : Rules39 (maskSets p w) H) :
    False := by
  obtain ⟨bs,⟨he,d,ns,hcat,hpaid⟩,hclean⟩ := hp
  rw [candidates,← he,List.flatMap_assoc] at hw
  obtain ⟨b,hb,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨j,hj,rfl⟩ := contains_word hw
  obtain ⟨ink,ids,hbudget⟩ := hpaid _ hb
  obtain ⟨rest,hr⟩ := hclean _ hb
  rw [catalogued,Bool.and_eq_true,Bool.and_eq_true] at hcat
  have hn : ∀ R ∈ maskSets p (cutAt (sheet b.1) j), code R ∈ ns :=
    fun _ hz => name_mem hcat.1.1 hcat.1.2 hz
  have hs : H.card = 3 := by have := hh.size;omega
  obtain ⟨X,Y,Z,hxy,hxz,hyz,rfl⟩ := card_eq_three.mp hs
  have hl := in_reserve ha hA hh hn (faithful hj hcat.2) hj hbudget
  rw [remainder,Bool.and_eq_true,beq_iff_eq] at hr
  rw [← hr.1,hit_any] at hl
  obtain ⟨r,hr',hi⟩ := hl
  rw [hit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at hi
  have hgrid := List.all_eq_true.mp hr.2 _ hr'
  rw [show r.pos = j by omega] at hgrid
  exact grid_excludes ha hA hgrid hh hxy hxz hyz

end RankCompetition.NR01.Odd.Ten.Verify.Triples
