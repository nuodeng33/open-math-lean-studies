import AllAxes56.Listed
import AllAxes56.J06N
import AllAxes56.J06P
import AllAxes56.J07P
import AllAxes56.J08N
import AllAxes56.J08P
import AllAxes56.J09P
import AllAxes56.J10N
import AllAxes56.J10P
import AllAxes56.J11P
import AllAxes56.J12N
import AllAxes56.J12P
import AllAxes56.J13P
import AllAxes56.J14N
import AllAxes56.J14P
import AllAxes56.J15P
import AllAxes56.J16N
import AllAxes56.J16P
import AllAxes56.J17P
import AllAxes56.J18N
import AllAxes56.J18P
import AllAxes56.J19P
import AllAxes56.J20N
import AllAxes56.J20P
import AllAxes56.J21P
import AllAxes56.J22N
import AllAxes56.J22P
import AllAxes56.J23P
import AllAxes56.J24N
import AllAxes56.J24P
import AllAxes56.J25P
import AllAxes56.J26N
import AllAxes56.J26P
import AllAxes56.J27P
import AllAxes56.J28N
import AllAxes56.J28P
import AllAxes56.J29P
import AllAxes56.J30N
import AllAxes56.J30P
import AllAxes56.J31P
import AllAxes56.J32N
import AllAxes56.J32P
import AllAxes56.J33P
import AllAxes56.J34N
import AllAxes56.J34P
import AllAxes56.J35P
import AllAxes56.J36N
import AllAxes56.J36P
import AllAxes56.J37P
import AllAxes56.J38N
import AllAxes56.J38P
import AllAxes56.J39P
import AllAxes56.J40N
import AllAxes56.J40P
import AllAxes56.J41P
import AllAxes56.J42N
import AllAxes56.J42P
import AllAxes56.J43P
import AllAxes56.J44N
import AllAxes56.J44P
import AllAxes56.J45P
import AllAxes56.J46N
import AllAxes56.J46P
import AllAxes56.J47P
import AllAxes56.J48N
import AllAxes56.J48P
import AllAxes56.J49P
import AllAxes56.J50N
import AllAxes56.J50P
import AllAxes56.J51P
import AllAxes56.J52N
import AllAxes56.J52P
import AllAxes56.J53P
import AllAxes56.J54N
import AllAxes56.J54P

/-! Assemble all signed certificates before bringing in earlier proofs
of the low-degree and degree-55 cases. -/
namespace AllAxes56
open Polynomial MultiplicationBudget Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem all_listed : Listed :=
    ⟨⟨⟨⟨⟨⟨J06N.axis,
         J06P.axis⟩,
        ⟨J07P.axis,
         J08N.axis⟩⟩,
       ⟨⟨J08P.axis,
         J09P.axis⟩,
        ⟨J10N.axis,
         ⟨J10P.axis,
          J11P.axis⟩⟩⟩⟩,
      ⟨⟨⟨J12N.axis,
         J12P.axis⟩,
        ⟨J13P.axis,
         J14N.axis⟩⟩,
       ⟨⟨J14P.axis,
         J15P.axis⟩,
        ⟨J16N.axis,
         ⟨J16P.axis,
          J17P.axis⟩⟩⟩⟩⟩,
     ⟨⟨⟨⟨J18N.axis,
         J18P.axis⟩,
        ⟨J19P.axis,
         J20N.axis⟩⟩,
       ⟨⟨J20P.axis,
         J21P.axis⟩,
        ⟨J22N.axis,
         ⟨J22P.axis,
          J23P.axis⟩⟩⟩⟩,
      ⟨⟨⟨J24N.axis,
         J24P.axis⟩,
        ⟨J25P.axis,
         ⟨J26N.axis,
          J26P.axis⟩⟩⟩,
       ⟨⟨J27P.axis,
         J28N.axis⟩,
        ⟨J28P.axis,
         ⟨J29P.axis,
          J30N.axis⟩⟩⟩⟩⟩⟩,
    ⟨⟨⟨⟨⟨J30P.axis,
         J31P.axis⟩,
        ⟨J32N.axis,
         J32P.axis⟩⟩,
       ⟨⟨J33P.axis,
         J34N.axis⟩,
        ⟨J34P.axis,
         ⟨J35P.axis,
          J36N.axis⟩⟩⟩⟩,
      ⟨⟨⟨J36P.axis,
         J37P.axis⟩,
        ⟨J38N.axis,
         J38P.axis⟩⟩,
       ⟨⟨J39P.axis,
         J40N.axis⟩,
        ⟨J40P.axis,
         ⟨J41P.axis,
          J42N.axis⟩⟩⟩⟩⟩,
     ⟨⟨⟨⟨J42P.axis,
         J43P.axis⟩,
        ⟨J44N.axis,
         J44P.axis⟩⟩,
       ⟨⟨J45P.axis,
         J46N.axis⟩,
        ⟨J46P.axis,
         ⟨J47P.axis,
          J48N.axis⟩⟩⟩⟩,
      ⟨⟨⟨J48P.axis,
         J49P.axis⟩,
        ⟨J50N.axis,
         ⟨J50P.axis,
          J51P.axis⟩⟩⟩,
       ⟨⟨J52N.axis,
         J52P.axis⟩,
        ⟨J53P.axis,
         ⟨J54N.axis,
          J54P.axis⟩⟩⟩⟩⟩⟩⟩

theorem all_axes : AxisTable := listed_table all_listed

theorem middle_both_signs (P : ℝ[X]) (hj : 6 ≤ P.natDegree) (h54 : P.natDegree ≤ 54) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0, Computes (inputs ℝ) 8 (P + C ε * X^56) :=
  middle all_axes P hj h54

#print axioms all_axes
#print axioms middle_both_signs
end AllAxes56
