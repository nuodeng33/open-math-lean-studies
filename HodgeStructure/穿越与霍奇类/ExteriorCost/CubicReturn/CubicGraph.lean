import CubicEntry

namespace CubicReturn

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def network (r : Input I J K) (x : Input I K L) (y : Input J K L)
    (s : Signs I J K L) :=
  ∑ i, ∑ j, ∑ k, ∑ l, r i j none * ((s.w i j k l * x i k l) * y j k l)

theorem network_eq {r : Input I J K} {x : Input I K L} {y : Input J K L}
    (s : Signs I J K L) {v w : ℝ} (hr : Conditions r v w)
    (hx : Conditions x v w) (hy : Conditions y v w) :
    network r x y s = link (⟨(slices r).b⟩ : Root I J) (slices x) (slices y) s := by
  have hh : (fun i j => r i j none) = (⟨(slices r).b⟩ : Root I J).val := by
    funext i j
    cases i <;> cases j
    · exact hr.base
    · exact quietZero (hr.middle _)
    · exact quietZero (hr.left _)
    · rfl
  simp only [network, link, slicesEqual hx, slicesEqual hy, ← hh]

theorem recover {r : Input I J K} {x : Input I K L} {y : Input J K L}
    (s : Signs I J K L) {v w b : ℝ} (hr : Conditions r v w)
    (hx : Conditions x v w) (hy : Conditions y v w) (hv : 0 ≤ v)
    (hb : 0 ≤ b) (hlim : b^2+2*b^3 ≤ 1) (hgate : energy x < 1+3*b^2) :
    0 < network r x y s := by
  rw [network_eq s hr hx hy]
  exact produce _ s (slicesNorm hr).b (slicesNorm hx) (slicesNorm hy) hv hb hlim
    (by rwa [energySlices hx])

theorem recoverExplicit {r : Input I J K} {x : Input I K L} {y : Input J K L}
    (s : Signs I J K L) {v w : ℝ} (hr : Conditions r v w)
    (hx : Conditions x v w) (hy : Conditions y v w) (hv : 0 ≤ v)
    (hgate : 43552*energy x < 100000) :
    0 < network r x y s := by
  rw [network_eq s hr hx hy]
  exact rationalGate _ s (slicesNorm hr).b (slicesNorm hx) (slicesNorm hy) hv
    (by rwa [energySlices hx])

end CubicReturn
