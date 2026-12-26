import RankCompetition.TR05.GroupAffine
import RankCompetition.TR05.GroupTest

/-!
The size inequality for all but one mode follows from ordinary
regularity. The test uses only one coefficient vector and its copies
at other columns, with their scalar amplitudes adjusted exactly.
-/

set_option autoImplicit false
noncomputable section

open Module NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n} (S : Finset (Fin d))


theorem total_ordinary (w : Space p r) (l : Cell n S) (q : Cell n Sᶜ) :
    NLA.TR06.Segre.sum (anchors p r) w (join S l q) =
      (chart p S).standard (chart p Sᶜ) (read S w) (read Sᶜ w) (amps w) l q := by
  simp only [NLA.TR06.Segre.sum,WithLp.ofLp_sum,Finset.sum_apply,summand,Chart.standard]

theorem residual_inj (w : Space p r)
    (h : ∀ v : Space p r, (∀ q, HasDerivAt
      (fun s : ℝ => NLA.TR06.Segre.sum (anchors p r) (w+s • v) q) 0 0) → v = 0)
    (hme : ∀ i, amps w i ≠ 0) (b : Fin r) (hf : (chart p S).Affine) :
    Function.Injective ((chart p Sᶜ).residual (read Sᶜ w) b) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  rintro ⟨c,z⟩ he
  let y := read S w
  let x := read Sᶜ w
  let m := amps w
  let v := Chart.changeFirst y m c b
  let u := Chart.changeLast m b z
  let a := pack S p v u c
  have ha : a = 0 := by
    apply h
    intro f
    rw [← join_split S f]
    let l : Cell n S := fun i => f i
    let q : Cell n Sᶜ := fun i => f i
    have ht := (chart p S).change_line (chart p Sᶜ) y x m c b z hf hme l q
    rw [show (chart p Sᶜ).residual x b (c,z) = 0 from he,Pi.zero_apply,mul_zero] at ht
    have hy (s : ℝ) : read S (w+s • a) = y + s • v := by
      change read S w + s • read S a = _
      rw [show read S a = v from read_pack ..]
    have hx (s : ℝ) : read Sᶜ (w+s • a) = x + s • u := by
      change read Sᶜ w + s • read Sᶜ a = _
      rw [show read Sᶜ a = u from read_compl_pack ..]
    simp_rw [total_ordinary,hy,hx]
    exact ht
  have hc : c = 0 := by
    have ho := congrArg (amps (p:=p)) ha
    exact ho
  have hu : u = 0 := by
    have ho := congrArg (read (p:=p) Sᶜ) ha
    rw [show read Sᶜ a = u from read_compl_pack ..] at ho
    exact ho
  have hz := congrFun hu b
  change (if b=b then (m b)⁻¹ • z else 0) = 0 at hz
  rw [ite_eq_left (show b=b from rfl)] at hz
  have hv := (smul_eq_zero.mp hz).resolve_left (inv_ne_zero (hme b))
  exact Prod.ext hc hv

theorem room_at (j : Fin d) (w : Space p r) (hr : 2 ≤ r)
    (hm : ∀ i, amps w i ≠ 0)
    (h : ∀ v : Space p r, (∀ q, HasDerivAt
      (fun s : ℝ => NLA.TR06.Segre.sum (anchors p r) (w+s • v) q) 0 0) → v = 0) :
    r + (∑ i ∈ ({j} : Finset (Fin d))ᶜ, (n i - 1)) ≤
      ∏ i ∈ ({j} : Finset (Fin d))ᶜ, n i := by
  have hi := residual_inj {j} w h hm ⟨0,by omega⟩ (Chart.singleton_affine p j)
  have he := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod,finrank_pi,finrank_pi,finrank_pi,Fintype.card_fin,
    card_coord,card_cell] at he
  exact he

end RankCompetition.TR05.Pair.Block
