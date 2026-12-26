import RankCompetition.TR05.FirstSplit
import RankCompetition.TR05.FanBatch
import RankCompetition.TR05.FanReserve

/-!
A batch test in the original Segre chart. Every batch has the same
pivot and generic tail, but only the active labels require separated
specializations in that batch.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open Confluence.Band Bundles

namespace Pair.Block
variable (S : Finset (Fin d))

theorem test_fan {a b : Fin r} (hab : a ≠ b) (w : Space p r) (hb : amps w b = 0)
    (hs : ∀ i ∈ ordinary a b, amps w i = 1)
    (hy : Fan.Detect (chart p Sᶜ) (chart p S) (labels a b hab) (read Sᶜ w) (read S w)) :
    Test a b w := by
  intro v ht hv
  have hg := (chart p S).silent (chart p Sᶜ) (labels a b hab)
    (read S w) (read S v) (read Sᶜ w) (read Sᶜ v) (amps w) (amps v) hb hs (by
      intro l q
      have h := hv (join S l q)
      simp_rw [formula S hab] at h
      exact h)
  obtain ⟨ha,hv',ht'⟩ := hy _ _ _ ht hg
  rw [← pack_read S v,ha,hv',ht']
  ext ⟨i,o⟩
  cases o with
  | none => rfl
  | some a =>
    obtain ⟨j,k⟩ := a
    simp only [pack,WithLp.ofLp_toLp]
    split <;> rfl

theorem witness_fan (p : Entry n) (hn : ∀ i, 2 ≤ n i) (hr : 2 ≤ r)
    (ht : 2 ≤ (Sᶜ).card)
    {h c R : ℕ} (hk : height n Sᶜ = h) (hc : c ≤ height n S + 1)
    (hR : r+R ≤ size n Sᶜ) (hp : h ≤ R) (hq : h ≤ c) (hw : r*h ≤ c*R)
    (hs : Fan.Supply p Sᶜ (Fan.cost h R)) :
    ∃ (a b : Fin r) (x : Space p r), a ≠ b ∧ x (time p a) = 0 ∧ Test a b x := by
  let a : Fin r := ⟨0,by omega⟩
  let b : Fin r := ⟨1,hr⟩
  have hab : a ≠ b := by simp [a,b]
  obtain ⟨F⟩ := Fan.Face.exists_face p hn ht
  have hh := tall hn Sᶜ
  obtain ⟨x,y,hy⟩ := Fan.batch F (labels a b hab) (chart p S) hr
    (show 2 ≤ h by omega) rfl rfl (by unfold Fan.Complete;ext; simp [labels,ordinary])
    ((card_coord p _).trans hk) (by rw [card_coord]; exact hc)
    (by rw [card_cell];exact hR) hp hq hw hs
  let m (i : Fin r) : ℝ := if i ∈ ordinary a b then 1 else 0
  refine ⟨a,b,pack S p y x m,hab,?_,?_⟩
  · change m a = 0
    simp [m,ordinary]
  apply test_fan S hab
  · simp [m,ordinary]
  · intro i hi; simp [m,hi]
  rw [read_pack,read_compl_pack]
  exact hy

end Pair.Block

theorem fan_axis (hd : 3 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d) (p : Entry n)
    {h R : ℕ} (hk : height n (univ.erase i) = h)
    (hR : r+R ≤ size n (univ.erase i))
    (hp : h ≤ R) (hq : h ≤ n i) (hw : r*h ≤ n i*R)
    (hs : Fan.Supply p (univ.erase i) (Fan.cost h R)) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  have ht : ({i} : Finset (Fin d))ᶜ = univ.erase i := by ext; simp
  have hh := hn i
  obtain ⟨a,b,x,hab,hx,hw⟩ := Pair.Block.witness_fan {i} p hn hr
    (by rw [card_compl,Fintype.card_fin,card_singleton];omega)
    (by rwa [ht]) (by simp [height];omega)
    (by rwa [ht]) hp hq hw (by rwa [ht])
  exact ⟨Pair.infinite_of_test hd hn hr hg hab hx hw,Pair.angular hd hn hr hg⟩

theorem fan_split (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d) (hi : ∀ j, n j ≤ n i)
    (p : Entry n) (hs : Fan.Supply p (univ.erase i) (Fan.reserve (height n (univ.erase i)))) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  by_cases ht : r ≤ n i
  · exact one_large_dichotomy (by omega) hn hr hg i ht
  by_cases hb : Pay (n i) (height n (univ.erase i)) (size n (univ.erase i)) r
  · exact first_split hd hn hr hg hi hb
  have hp := hn i
  have hc : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  have hh := tall hn (univ.erase i)
  have ha := split_count (by omega) hn hr hg i
  obtain ⟨hq,hm⟩ := Fan.small_axis hr (by omega) (by omega) ha hb hs
  obtain ⟨R,h₁,h₂,h₃,h₄⟩ := Fan.select ha (by omega) (by omega) (by omega) hm
  exact fan_axis (by omega) hn hr hg i p rfl h₂ h₁ hq h₃ (hs.mono h₄)

theorem fan_binary (hd : 12 ≤ d) (hn : ∀ j, 2 ≤ n j) (hr : 2 ≤ r)
    (hg : GenericComplexIdentifiable n r) (i : Fin d) (hi : ∀ j, n j ≤ n i)
    {m : ℕ} (hm : 7*m < d)
    (hh : Fan.reserve (height n (univ.erase i)) ^ 3 * 3^m < 4^m) :
    InfiniteMean n r ∧ FiniteAngularMean n r := by
  let p : Entry n := fun j => ⟨0,by have := hn j;omega⟩
  have hc : (univ.erase i).card+1 = d := by simpa using card_erase_add_one (mem_univ i)
  exact fan_split hd hn hr hg i hi p (Fan.supply_binary _ hn (by omega) hh)

end RankCompetition.TR05
