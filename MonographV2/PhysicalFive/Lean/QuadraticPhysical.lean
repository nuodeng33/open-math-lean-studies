import QuadraticHensel
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Topology Filter
noncomputable section
def physical : E := (.add (.add (.lit (-154794791074684552)) (.mul .y (.add (.lit (-58895993016499936)) (.mul .y (.add (.lit (-130186233837877228 / 3)) (.mul .y (.lit (-206305911161275244 / 3)))))))) (.mul .v (.add (.add (.lit (-3357646701858955132 / 3)) (.mul .y (.add (.lit (-758600753552083552 / 3)) (.mul .y (.add (.lit (591597182163152209)) (.mul .y (.add (.lit (42825377617491546)) (.mul .y (.lit (-84016772960219 / 12)))))))))) (.mul .v (.add (.add (.lit (-801591394253616197 / 3)) (.mul .y (.add (.lit (-4262863784697536887 / 3)) (.mul .y (.add (.lit (-3791728560472354645 / 6)) (.mul .y (.lit (-25378465197750148 / 3)))))))) (.mul .v (.add (.add (.lit (67739935945920711121 / 12)) (.mul .y (.add (.lit (13647417998770391407 / 3)) (.mul .y (.lit (190246061076570983 / 12)))))) (.mul .v (.add (.add (.lit (-14783291951671578709 / 3)) (.mul .y (.lit (-2863716667821789725)))) (.mul .v (.lit (2455605373955730821 / 3))))))))))))
theorem physical_val (v y:ℝ):physical.val v y=finiteRowP y v := rfl
theorem physical_simple {y:ℝ} (hy:Phi y=0) : physical.val 0 y=0 ∧ physical.yy.val 0 y≠0 := by
 have eq : physical.yy.val 0 y=finiteRowDY y 0 := (deriv_val physical 0 y).unique (finiteRow_deriv y 0)
 rw [physical_val,eq]
 have c:(-11/205423797:ℝ)*136949198^2≠0:=by norm_num
 constructor
 · rw [show finiteRowP y 0=((-11/205423797:ℝ)*136949198^2)*Phi y by unfold finiteRowP Phi;ring,hy,mul_zero]
 · rw [show finiteRowDY y 0=((-11/205423797:ℝ)*136949198^2)*phiPrime y by unfold finiteRowDY phiPrime;ring]
   exact mul_ne_zero c (ne_of_gt (phiPrime_pos y))
/-- Local analytic uniform reconstruction of the actual lower rows in the two
symmetric marked-position coordinates, not restricted by discriminant sign.
Whenever a nearby quadratic has a real root, the original two rows hold there. -/
theorem physical_quadratic_branch {y:ℝ} (hy:Phi y=0) :
 ∃ u:Q→Q, AnalyticAt ℝ u (0,0) ∧ (u (0,0)).1=y ∧
 (∀ᶠ p in 𝓝 ((0,0):Q),physical.lift p (u p)=(0,0)) ∧
 ∀ᶠ pt in 𝓝 (((0,0):Q),(0:ℝ)),pt.2^2=pt.1.1*pt.2-pt.1.2 →
 let Y:=evalRoot pt.2 (u pt.1)
 reciprocalRows pt.2 Y (upperArm pt.2 Y)=(0,0) := by
 obtain ⟨hz,hn⟩:=physical_simple hy
 obtain ⟨u,ua,ub,realRoots⟩:=analytic_two_root physical hz hn
 have root0:(u (0,0)).1=y:=congrArg Prod.fst ub.start
 refine ⟨u,ua,root0,ub.solves,?_⟩
 have cu : ContinuousAt (fun s:Q×ℝ=>u s.1) ((0,0),0) := ua.continuousAt.comp (f:=@Prod.fst Q ℝ) (x:=(((0,0):Q),(0:ℝ))) (continuousAt_fst (p:=(((0,0):Q),(0:ℝ))))
 have ycont : ContinuousAt (fun s:Q×ℝ=>evalRoot s.2 (u s.1)) ((0,0),0) := by
   unfold evalRoot
   exact (continuousAt_fst.comp cu).add (continuousAt_snd.mul (continuousAt_snd.comp cu))
 have dcont : ContinuousAt (fun s:Q×ℝ=>upperDen s.2 (evalRoot s.2 (u s.1))) ((0,0),0) := by
   unfold upperDen;fun_prop
 have nz:= dcont.eventually_ne (show upperDen 0 (evalRoot 0 (u (0,0)))≠0 by norm_num [upperDen])
 have ok:= (continuousAt_fst (p:=(((0,0):Q),(0:ℝ)))).tendsto.eventually realRoots
 filter_upwards [ok,nz] with pt hRoot hd ht
 dsimp only
 let v:=pt.2
 let Y:=evalRoot v (u pt.1)
 have hP:finiteRowP Y v=0:=hRoot v ht
 apply Prod.ext
 · have e:=finiteRow_cleared v Y hd
   rw [hP] at e
   exact (mul_eq_zero.mp e).resolve_right (pow_ne_zero 2 hd)
 · rw [upper_row_linear];change (-11/183184128)*(upperDen v Y*(-upperOff v Y/upperDen v Y)+upperOff v Y)=0
   field_simp [show upperDen v Y≠0 from hd];ring
#print axioms physical_quadratic_branch
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
