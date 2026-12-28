import MarkAltA00
import MarkAltA01
import MarkAltA02
import MarkAltA03
import MarkAltA04
import MarkAltA05
import MarkAltA06
import MarkAltA07
import MarkAltA08
import MarkAltA09
import MarkAltA10
import MarkAltA11
import MarkAltA12
import MarkAltA13
import MarkAltA14
import MarkAltA15
import MarkAltA16
import MarkAltA17
import MarkAltA18
import MarkAltA19
import MarkAltA20
import MarkAltB00
import MarkAltB01
import MarkAltB02
import MarkAltB03
import MarkAltB04
import MarkAltB05
import MarkAltB06
import MarkAltB07
import MarkAltB08
import MarkAltB09
import MarkAltB10
import MarkAltB11
import MarkAltB12
import MarkAltB13
import MarkAltB14
import MarkAltB15
import MarkAltB16
import MarkAltB17
import MarkAltB18
import MarkAltB19
import MarkAltB20

namespace MF25.MarkAlt
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option linter.style.longLine false

def residues (alt : Bool) : Fin 21 → K :=
  if alt then ![505549, 1490614, 73239, 106385, 1046448, 215044, 353974, 1995016, 1011184, 1232319, 839655, 1080894, 1135822, 1944963, 331475, 2030706, 1763653, 144166, 1993018, 427216, 1886521] else ![1460334, 1434850, 1136159, 560160, 312981, 207140, 320559, 9814, 1634715, 637116, 11720, 358324, 1442201, 841807, 970274, 5216, 1344937, 1063569, 877772, 869719, 933394]

def responseColumns (alt : Bool) : Fin 21 → Mat 43 3 :=
  if alt then ![B00.inverseCols, B01.inverseCols, B02.inverseCols, B03.inverseCols, B04.inverseCols, B05.inverseCols, B06.inverseCols, B07.inverseCols, B08.inverseCols, B09.inverseCols, B10.inverseCols, B11.inverseCols, B12.inverseCols, B13.inverseCols, B14.inverseCols, B15.inverseCols, B16.inverseCols, B17.inverseCols, B18.inverseCols, B19.inverseCols, B20.inverseCols] else ![A00.inverseCols, A01.inverseCols, A02.inverseCols, A03.inverseCols, A04.inverseCols, A05.inverseCols, A06.inverseCols, A07.inverseCols, A08.inverseCols, A09.inverseCols, A10.inverseCols, A11.inverseCols, A12.inverseCols, A13.inverseCols, A14.inverseCols, A15.inverseCols, A16.inverseCols, A17.inverseCols, A18.inverseCols, A19.inverseCols, A20.inverseCols]


/-- Both complete lists in lexicographic pair order. -/
theorem all_determinants (alt : Bool) (s : Fin 21) :
    (physical alt s).det = residues alt s := by
  cases alt <;> fin_cases s
  · exact A00.determinant
  · exact A01.determinant
  · exact A02.determinant
  · exact A03.determinant
  · exact A04.determinant
  · exact A05.determinant
  · exact A06.determinant
  · exact A07.determinant
  · exact A08.determinant
  · exact A09.determinant
  · exact A10.determinant
  · exact A11.determinant
  · exact A12.determinant
  · exact A13.determinant
  · exact A14.determinant
  · exact A15.determinant
  · exact A16.determinant
  · exact A17.determinant
  · exact A18.determinant
  · exact A19.determinant
  · exact A20.determinant
  · exact B00.determinant
  · exact B01.determinant
  · exact B02.determinant
  · exact B03.determinant
  · exact B04.determinant
  · exact B05.determinant
  · exact B06.determinant
  · exact B07.determinant
  · exact B08.determinant
  · exact B09.determinant
  · exact B10.determinant
  · exact B11.determinant
  · exact B12.determinant
  · exact B13.determinant
  · exact B14.determinant
  · exact B15.determinant
  · exact B16.determinant
  · exact B17.determinant
  · exact B18.determinant
  · exact B19.determinant
  · exact B20.determinant

theorem all_units (alt : Bool) (s : Fin 21) : (physical alt s).det ≠ 0 := by
  rw [all_determinants]
  revert alt s
  decide +kernel

/-- The responses include both prefix rows d,e to each of Y₃,Y₅,Y₆. -/
theorem all_responses (alt : Bool) (s : Fin 21) :
    ∀ i j, responseColumns alt s i j = (physical alt s)⁻¹ i (slots j) := by
  cases alt <;> fin_cases s
  · exact A00.responses
  · exact A01.responses
  · exact A02.responses
  · exact A03.responses
  · exact A04.responses
  · exact A05.responses
  · exact A06.responses
  · exact A07.responses
  · exact A08.responses
  · exact A09.responses
  · exact A10.responses
  · exact A11.responses
  · exact A12.responses
  · exact A13.responses
  · exact A14.responses
  · exact A15.responses
  · exact A16.responses
  · exact A17.responses
  · exact A18.responses
  · exact A19.responses
  · exact A20.responses
  · exact B00.responses
  · exact B01.responses
  · exact B02.responses
  · exact B03.responses
  · exact B04.responses
  · exact B05.responses
  · exact B06.responses
  · exact B07.responses
  · exact B08.responses
  · exact B09.responses
  · exact B10.responses
  · exact B11.responses
  · exact B12.responses
  · exact B13.responses
  · exact B14.responses
  · exact B15.responses
  · exact B16.responses
  · exact B17.responses
  · exact B18.responses
  · exact B19.responses
  · exact B20.responses

theorem each_pair (alt : Bool) (i j : Fin 7) (lt : i < j) :
    ∃ s, fst s = i ∧ snd s = j ∧
      (physical alt s).det = residues alt s ∧ (physical alt s).det ≠ 0 ∧
      ∀ r k, responseColumns alt s r k = (physical alt s)⁻¹ r (slots k) := by
  obtain ⟨s,hi,hj⟩ := (pair_order.1 _ _).mp lt
  exact ⟨s,hi,hj,all_determinants _ _,all_units _ _,all_responses _ _⟩

#print axioms all_determinants
#print axioms all_units
#print axioms all_responses
#print axioms each_pair

end MF25.MarkAlt
