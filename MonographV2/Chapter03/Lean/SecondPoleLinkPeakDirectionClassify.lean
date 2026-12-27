import SecondPoleLinkPeakDirectionCorners
import SecondPoleLinkPeakDirectionPanelConstant02
import SecondPoleLinkPeakDirectionPanelConstant06
import SecondPoleLinkPeakDirectionPanelOpen04
import SecondPoleLinkPeakDirectionPanelOpen07
import SecondPoleLinkPeakDirectionPanelOpen10
import SecondPoleLinkPeakDirectionPanelPins03
import SecondPoleLinkPeakDirectionPanelPins05
import SecondPoleLinkPeakDirectionPanelPins08

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection
noncomputable section
set_option maxHeartbeats 66000000
set_option maxRecDepth 68000
variable {K : Type} [Field K] [CharP K 31] {x : Fin 11→K}

theorem step00 (B : Pending.Boundary) (done : AxisExcluded) (u c : Bool) (o : Fin 4) :
    Marked ⟨0,none,u,c,o⟩ x → Corner x ⟨0,none,u,c,o⟩ := by
  cases u <;> cases c
  · exact fun h => (main_reject done h).elim
  · fin_cases o
    · exact fun _ => .te0001w
    · exact fun _ => .te0001b
    · exact fun h => (reject_te0001g h).elim
    · exact fun h => (reject_te0001r h).elim
  · fin_cases o
    · exact fun h => (reject_te0010w B h).elim
    · exact fun h => (reject_te0010b B h).elim
    · exact fun h => (reject_te0010g h).elim
    · exact fun h => (reject_te0010r h).elim
  · fin_cases o
    · exact fun h => (reject_te0011w h).elim
    · exact fun h => (reject_te0011b h).elim
    · exact fun h => (reject_te0011g h).elim
    · exact fun h => (reject_te0011r h).elim
#print axioms step00

theorem step01 (B : Pending.Boundary) (u c : Bool) (o : Fin 4) :
    Marked ⟨0,some 0,u,c,o⟩ x → Corner x ⟨0,some 0,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te0100w B h).elim
    · exact fun h => (reject_te0100b B h).elim
    · exact fun h => (reject_te0100g h).elim
    · exact fun h => (reject_te0100r h).elim
  · fin_cases o
    · exact fun _ => .te0101w
    · exact fun h => (reject_te0101b h).elim
    · exact fun h => (reject_te0101g h).elim
    · exact fun h => (reject_te0101r h).elim
  · fin_cases o
    · exact fun h => (reject_te0110w B h).elim
    · exact fun h => (reject_te0110b h).elim
    · exact fun h => (reject_te0110g h).elim
    · exact fun h => (reject_te0110r h).elim
  · fin_cases o
    · exact fun h => (reject_te0111w h).elim
    · exact fun h => (reject_te0111b h).elim
    · exact fun h => (reject_te0111g h).elim
    · exact fun h => (reject_te0111r h).elim
#print axioms step01

theorem step03 (B : Pending.Boundary) (u c : Bool) (o : Fin 4) :
    Marked ⟨0,some 1,u,c,o⟩ x → Corner x ⟨0,some 1,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te0300w B h).elim
    · exact fun h => .te0300b (force_te0300b_c B h) (force_te0300b_d B h) (force_te0300b_t B h)
    · exact fun h => (reject_te0300g h).elim
    · exact fun h => (reject_te0300r h).elim
  · fin_cases o
    · exact fun h => (reject_te0301w h).elim
    · exact fun h => (reject_te0301b h).elim
    · exact fun h => (reject_te0301g h).elim
    · exact fun h => (reject_te0301r h).elim
  · fin_cases o
    · exact fun h => (reject_te0310w B h).elim
    · exact fun h => (reject_te0310b h).elim
    · exact fun h => (reject_te0310g h).elim
    · exact fun h => .te0310r (force_te0310r_c h) (force_te0310r_d h) (force_te0310r_f h) (force_te0310r_s h) (force_te0310r_t h)
  · fin_cases o
    · exact fun h => (reject_te0311w h).elim
    · exact fun h => (reject_te0311b h).elim
    · exact fun h => (reject_te0311g h).elim
    · exact fun h => (reject_te0311r h).elim
#print axioms step03

theorem step04 (B : Pending.Boundary) (u c : Bool) (o : Fin 4) :
    Marked ⟨0,some 2,u,c,o⟩ x → Corner x ⟨0,some 2,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te0400w B h).elim
    · exact fun h => (reject_te0400b B h).elim
    · exact fun h => (reject_te0400g h).elim
    · exact fun h => (reject_te0400r h).elim
  · fin_cases o
    · exact fun _ => .te0401w
    · exact fun h => .te0401b (force_te0401b_d h) (force_te0401b_f h) (force_te0401b_g h) (force_te0401b_r h) (force_te0401b_s h) (force_te0401b_x h)
    · exact fun h => (reject_te0401g h).elim
    · exact fun h => (reject_te0401r h).elim
  · fin_cases o
    · exact fun h => (reject_te0410w B h).elim
    · exact fun h => (reject_te0410b B h).elim
    · exact fun h => (reject_te0410g h).elim
    · exact fun h => (reject_te0410r h).elim
  · fin_cases o
    · exact fun h => (reject_te0411w h).elim
    · exact fun h => .te0411b (force_te0411b_d h) (force_te0411b_f h) (force_te0411b_g h) (force_te0411b_r h) (force_te0411b_s h) (force_te0411b_x h)
    · exact fun h => (reject_te0411g h).elim
    · exact fun h => (reject_te0411r h).elim
#print axioms step04

theorem step10 (B : Pending.Boundary) (u c : Bool) (o : Fin 4) :
    Marked ⟨1,none,u,c,o⟩ x → Corner x ⟨1,none,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => .te1000w (force_te1000w_b B h) (force_te1000w_d B h) (force_te1000w_g h) (force_te1000w_r B h) (force_te1000w_s B h) (force_te1000w_t B h) (force_te1000w_u B h) (force_te1000w_x B h)
    · exact fun h => (reject_te1000b B h).elim
    · exact fun h => (reject_te1000g h).elim
    · exact fun h => (reject_te1000r h).elim
  · fin_cases o
    · exact fun h => .te1001w (force_te1001w_b h) (force_te1001w_d h) (force_te1001w_g h) (force_te1001w_r h) (force_te1001w_s h) (force_te1001w_t h) (force_te1001w_u h) (force_te1001w_x h)
    · exact fun h => (reject_te1001b h).elim
    · exact fun h => (reject_te1001g h).elim
    · exact fun h => (reject_te1001r h).elim
  · fin_cases o
    · exact fun h => (reject_te1010w h).elim
    · exact fun h => (reject_te1010b h).elim
    · exact fun h => (reject_te1010g h).elim
    · exact fun h => (reject_te1010r h).elim
  · fin_cases o
    · exact fun h => (reject_te1011w h).elim
    · exact fun h => (reject_te1011b h).elim
    · exact fun h => (reject_te1011g h).elim
    · exact fun h => (reject_te1011r h).elim
#print axioms step10

theorem step11 (u c : Bool) (o : Fin 4) :
    Marked ⟨1,some 0,u,c,o⟩ x → Corner x ⟨1,some 0,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te1100w h).elim
    · exact fun h => (reject_te1100b h).elim
    · exact fun h => (reject_te1100g h).elim
    · exact fun h => (reject_te1100r h).elim
  · fin_cases o
    · exact fun h => (reject_te1101w h).elim
    · exact fun h => (reject_te1101b h).elim
    · exact fun h => (reject_te1101g h).elim
    · exact fun h => (reject_te1101r h).elim
  · fin_cases o
    · exact fun h => (reject_te1110w h).elim
    · exact fun h => (reject_te1110b h).elim
    · exact fun h => (reject_te1110g h).elim
    · exact fun h => (reject_te1110r h).elim
  · fin_cases o
    · exact fun h => (reject_te1111w h).elim
    · exact fun h => (reject_te1111b h).elim
    · exact fun h => (reject_te1111g h).elim
    · exact fun h => (reject_te1111r h).elim
#print axioms step11

theorem step13 (B : Pending.Boundary) (u c : Bool) (o : Fin 4) :
    Marked ⟨1,some 1,u,c,o⟩ x → Corner x ⟨1,some 1,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te1300w B h).elim
    · exact fun h => (reject_te1300b h).elim
    · exact fun h => (reject_te1300g h).elim
    · exact fun h => (reject_te1300r h).elim
  · fin_cases o
    · exact fun h => (reject_te1301w h).elim
    · exact fun h => (reject_te1301b h).elim
    · exact fun h => (reject_te1301g h).elim
    · exact fun h => (reject_te1301r h).elim
  · fin_cases o
    · exact fun h => (reject_te1310w h).elim
    · exact fun h => (reject_te1310b h).elim
    · exact fun h => (reject_te1310g h).elim
    · exact fun h => (reject_te1310r h).elim
  · fin_cases o
    · exact fun h => (reject_te1311w h).elim
    · exact fun h => (reject_te1311b h).elim
    · exact fun h => (reject_te1311g h).elim
    · exact fun h => (reject_te1311r h).elim
#print axioms step13

theorem step14 (B : Pending.Boundary) (u c : Bool) (o : Fin 4) :
    Marked ⟨1,some 2,u,c,o⟩ x → Corner x ⟨1,some 2,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te1400w B h).elim
    · exact fun h => (reject_te1400b h).elim
    · exact fun h => (reject_te1400g h).elim
    · exact fun h => (reject_te1400r h).elim
  · fin_cases o
    · exact fun h => (reject_te1401w h).elim
    · exact fun h => (reject_te1401b h).elim
    · exact fun h => (reject_te1401g h).elim
    · exact fun h => (reject_te1401r h).elim
  · fin_cases o
    · exact fun h => (reject_te1410w h).elim
    · exact fun h => (reject_te1410b h).elim
    · exact fun h => (reject_te1410g h).elim
    · exact fun h => (reject_te1410r h).elim
  · fin_cases o
    · exact fun h => (reject_te1411w h).elim
    · exact fun h => (reject_te1411b h).elim
    · exact fun h => (reject_te1411g h).elim
    · exact fun h => (reject_te1411r h).elim
#print axioms step14

theorem step20 (u c : Bool) (o : Fin 4) :
    Marked ⟨2,none,u,c,o⟩ x → Corner x ⟨2,none,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => .te2000w (force_te2000w_b h) (force_te2000w_c h) (force_te2000w_d h) (force_te2000w_g h) (force_te2000w_r h) (force_te2000w_t h) (force_te2000w_x h)
    · exact fun h => (reject_te2000b h).elim
    · exact fun h => (reject_te2000g h).elim
    · exact fun h => (reject_te2000r h).elim
  · fin_cases o
    · exact fun h => (reject_te2001w h).elim
    · exact fun h => (reject_te2001b h).elim
    · exact fun h => (reject_te2001g h).elim
    · exact fun h => (reject_te2001r h).elim
  · fin_cases o
    · exact fun h => .te2010w (force_te2010w_b h) (force_te2010w_c h) (force_te2010w_d h) (force_te2010w_g h) (force_te2010w_r h) (force_te2010w_t h)
    · exact fun h => (reject_te2010b h).elim
    · exact fun h => (reject_te2010g h).elim
    · exact fun h => (reject_te2010r h).elim
  · fin_cases o
    · exact fun h => (reject_te2011w h).elim
    · exact fun h => (reject_te2011b h).elim
    · exact fun h => (reject_te2011g h).elim
    · exact fun h => (reject_te2011r h).elim
#print axioms step20

theorem step21 (u c : Bool) (o : Fin 4) :
    Marked ⟨2,some 0,u,c,o⟩ x → Corner x ⟨2,some 0,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te2100w h).elim
    · exact fun h => (reject_te2100b h).elim
    · exact fun h => (reject_te2100g h).elim
    · exact fun h => (reject_te2100r h).elim
  · fin_cases o
    · exact fun h => (reject_te2101w h).elim
    · exact fun h => (reject_te2101b h).elim
    · exact fun h => (reject_te2101g h).elim
    · exact fun h => (reject_te2101r h).elim
  · fin_cases o
    · exact fun h => (reject_te2110w h).elim
    · exact fun h => (reject_te2110b h).elim
    · exact fun h => (reject_te2110g h).elim
    · exact fun h => (reject_te2110r h).elim
  · fin_cases o
    · exact fun h => (reject_te2111w h).elim
    · exact fun h => (reject_te2111b h).elim
    · exact fun h => (reject_te2111g h).elim
    · exact fun h => (reject_te2111r h).elim
#print axioms step21

theorem step23 (u c : Bool) (o : Fin 4) :
    Marked ⟨2,some 1,u,c,o⟩ x → Corner x ⟨2,some 1,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te2300w h).elim
    · exact fun h => (reject_te2300b h).elim
    · exact fun h => (reject_te2300g h).elim
    · exact fun h => (reject_te2300r h).elim
  · fin_cases o
    · exact fun h => (reject_te2301w h).elim
    · exact fun h => (reject_te2301b h).elim
    · exact fun h => (reject_te2301g h).elim
    · exact fun h => (reject_te2301r h).elim
  · fin_cases o
    · exact fun h => (reject_te2310w h).elim
    · exact fun h => .te2310b (force_te2310b_c h) (force_te2310b_d h) (force_te2310b_g h) (force_te2310b_r h) (force_te2310b_t h)
    · exact fun h => (reject_te2310g h).elim
    · exact fun h => (reject_te2310r h).elim
  · fin_cases o
    · exact fun h => (reject_te2311w h).elim
    · exact fun h => (reject_te2311b h).elim
    · exact fun h => (reject_te2311g h).elim
    · exact fun h => (reject_te2311r h).elim
#print axioms step23

theorem step24 (u c : Bool) (o : Fin 4) :
    Marked ⟨2,some 2,u,c,o⟩ x → Corner x ⟨2,some 2,u,c,o⟩ := by
  cases u <;> cases c
  · fin_cases o
    · exact fun h => (reject_te2400w h).elim
    · exact fun h => (reject_te2400b h).elim
    · exact fun h => (reject_te2400g h).elim
    · exact fun h => (reject_te2400r h).elim
  · fin_cases o
    · exact fun h => (reject_te2401w h).elim
    · exact fun h => (reject_te2401b h).elim
    · exact fun h => (reject_te2401g h).elim
    · exact fun h => (reject_te2401r h).elim
  · fin_cases o
    · exact fun h => (reject_te2410w h).elim
    · exact fun h => (reject_te2410b h).elim
    · exact fun h => (reject_te2410g h).elim
    · exact fun h => (reject_te2410r h).elim
  · fin_cases o
    · exact fun h => (reject_te2411w h).elim
    · exact fun h => (reject_te2411b h).elim
    · exact fun h => (reject_te2411g h).elim
    · exact fun h => (reject_te2411r h).elim
#print axioms step24

theorem classify (B : Pending.Boundary) (done : AxisExcluded)
    (d : Key) (h : Marked d x) : Corner x d := by
  obtain ⟨i,t,u,c,o⟩ := d
  fin_cases i
  · cases t with
    | none => exact step00 B done u c o h
    | some j =>
      fin_cases j
      · exact step01 B u c o h
      · exact step03 B u c o h
      · exact step04 B u c o h
  · cases t with
    | none => exact step10 B u c o h
    | some j =>
      fin_cases j
      · exact step11 u c o h
      · exact step13 B u c o h
      · exact step14 B u c o h
  · cases t with
    | none => exact step20 u c o h
    | some j =>
      fin_cases j
      · exact step21 u c o h
      · exact step23 u c o h
      · exact step24 u c o h

#print axioms classify

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
