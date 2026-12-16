import O4V2CertAnchor
import O4V2Cert5
/-! # Passing from homogeneous cones back to all signed rows -/
namespace MAIS.O4.V2.Cert.Tree
noncomputable section
open Set Slice MAIS.O4.Dense.Pack

theorem cover (i j : Bool) {y z t : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t) :
    Region i j 1 y z t := by
  have rows : Good i j ⟨⟨1,0,0,0⟩,⟨0,1,0,0⟩,⟨0,0,1,0⟩,⟨0,0,0,1⟩⟩ := by
    cases i <;> cases j
    · exact t52
    · exact t158
    · exact t105
    · exact t755
  let u : Pt := ![1,y,z,t]
  have hu : ∀ k, 0 ≤ u k := by intro k; fin_cases k <;> simp [u,hy,hz,ht]
  simpa [V.ap_eq,V.eval,u] using rows u hu

def CenterClaim (b : ℝ) :=
  ∀ y z w : ℝ, y ∈ Icc (79/160:ℝ) (81/160) → z ∈ Icc (79/160:ℝ) (81/160) →
    w ∈ Icc (1/80:ℝ) (1/40) →
    crossScore (-y) (-z) w ^ 2 ≤ Tgt (A b) (κ0 b) (-y) (-z) * sqScore (-y) (-z) w

theorem toInterior {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0)
    (hm : CenterClaim b) : InteriorMargin (A b) (κ0 b) := by
  intro u v w hu hv _ hw
  let t := |u| + |v| - (w + relu u + relu v)
  have ht : 0 ≤ t := sub_nonneg.mpr hw.le
  have emb (r : ℝ) : ∃ i : Bool, mag i |r| = r ∧ (if i then |r| else 0) = |r| - relu r := by
    rcases le_total r 0 with h|h
    · refine ⟨true,?_⟩
      simp [mag,abs_of_nonpos h,relu,max_eq_left h]
    · refine ⟨false,?_⟩
      simp [mag,abs_of_nonneg h,relu,max_eq_right h]
  obtain ⟨i,hi,hi'⟩ := emb u
  obtain ⟨j,hj,hj'⟩ := emb v
  have he : off i j |u| |v| t = w := by rw [off,hi',hj']; unfold t; ring
  rcases cover i j (abs_nonneg u) (abs_nonneg v) ht with h|⟨rfl,rfl,h⟩
  · have hh := packed hb hn (show 0 < |u| by linarith [hu.1]) (show 0 < |v| by linarith [hv.1]) h
    simpa only [hi,hj,he] using hh
  · have h' : |u|+|v|-t = w := he
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h
    have hh := hm |u| |v| w ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩
        ⟨by linarith,by linarith⟩
    change -|u| = u at hi
    change -|v| = v at hj
    rwa [hi,hj] at hh

#print axioms cover
#print axioms toInterior
end
end MAIS.O4.V2.Cert.Tree

