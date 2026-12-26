import RankCompetition.TR05.GroupCapacity
import RankCompetition.TR05.GroupOrdinary
import RankCompetition.TR05.SlotIndex

/-!
Generic complex identifiability gives ordinary tangent independence
in the very same real affine chart as the confluence computation.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n}

open RankCompetition.TR05.Confluence

theorem sum_affine (w : Space p r) (f : Entry n) :
    NLA.TR06.Segre.sum (anchors p r) w f =
      ∑ i, amps w i * (chart p univ).val (read univ w i) (fun j => f j) := by
  let S : Finset (Fin d) := univ
  have he : (fun i : ↥Sᶜ => f i) = (chart p Sᶜ).pivot := by
    funext i
    exact ((mem_compl.mp i.property) (mem_univ _)).elim
  have h := total_ordinary S w (fun i => f i) (fun i => f i)
  rw [join_split S,he] at h
  simpa only [Chart.standard,Chart.tensor,Chart.val_pivot,mul_one] using h

theorem raw_derivative (w v : Space p r) (f : Entry n) :
    HasDerivAt (fun s : ℝ => NLA.TR06.Segre.sum (anchors p r) (w+s • v) f)
      ((∑ i, tangent (chart p univ) (read univ w i)
        (amps v i,amps w i • read univ v i)) (fun j => f j)) 0 := by
  let C := chart p univ
  let q : Cell n univ := fun j => f j
  simp_rw [sum_affine]
  rw [Finset.sum_apply]
  refine HasDerivAt.fun_sum ?_
  intro i _
  have h := (Chart.line (amps w i) (amps v i)).fun_mul
    (C.val_line (read univ w i) (read univ v i) q)
  simpa only [zero_smul,add_zero,zero_mul,tangent_apply,map_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] using! h

theorem unrestricted_tangents (p : Entry n) (hd : 0 < d) (hn : ∀ i, 0 < n i)
    (hr : 2 ≤ r) (hg : GenericComplexIdentifiable n r) :
    ∃ x : Fin r → Pt (Coord p univ), ∀ u : Fin r → Tang (Coord p univ),
      ∑ i, tangent (chart p univ) (x i) (u i) = 0 → u = 0 := by
  obtain ⟨w,hw,ho⟩ := ordinary_point p hd hn hr hg
  refine ⟨read univ w,?_⟩
  intro u hu
  let z (i) := (amps w i)⁻¹ • (u i).2
  let v := pack univ p z 0 (fun i => (u i).1)
  have hz : v = 0 := by
    apply ho
    intro q
    have he (i) : (amps v i,amps w i • read univ v i) = u i := by
      simp [v,z,smul_smul,hw]
    have ht := raw_derivative w v q
    simp_rw [he,hu,Pi.zero_apply] at ht
    exact ht
  funext i
  have ht : (u i).1 = 0 := congrArg (fun a : Space p r => amps a i) hz
  have hc := congrArg (read (p:=p) univ) hz
  rw [show read univ v = z from read_pack ..] at hc
  have hv : (amps w i)⁻¹ • (u i).2 = 0 := congrFun hc i
  exact Prod.ext ht ((smul_eq_zero.mp hv).resolve_left (inv_ne_zero (hw i)))

end RankCompetition.TR05.Pair.Block
