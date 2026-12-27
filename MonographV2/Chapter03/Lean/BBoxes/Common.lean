module

public import MatrixCertificates.Degree32CubicModel

/-! A common 33-coordinate coefficient cube. Retain the actual root of the dyadic
system in its parameter box, including the shared motion of slots 3 and 5. -/
@[expose] public section
namespace MultiplicationBudget.BBoxes
open MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
set_option maxHeartbeats 1500000
set_option maxRecDepth 48000

def eta : ℤ := 2^32
def radius : ℤ := 2^48

def target : Fin 33 → ℤ := ![0,0,0,0,0,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,-1208925819614629174706176,0,1208925819614629174706176,0,-1208925819614629174706176,0,1208925819614629174706176]

def slot : Fin 35 → Option (Fin 33) :=
  ![some 0,none,some 2,some 1,some 3,some 1,some 7,some 8,some 4,some 5,some 6,some 13,some 14,some 15,some 9,some 10,some 11,some 12,some 21,some 22,some 23,some 24,some 16,some 17,some 18,some 19,some 20,some 25,some 26,some 27,some 28,some 29,some 30,some 31,some 32]

def center (z : Fin 33 → ℤ) : Fin 35 → ℤ :=
  ![z 0,0,z 2,z 1 + scale,z 3,z 1,z 7,z 8,z 4,z 5,z 6,
    z 13,z 14,z 15,z 9,z 10,z 11,z 12,z 21,z 22,z 23,z 24,
    z 16,z 17,z 18,z 19,z 20,z 25,z 26,z 27,z 28,z 29,z 30,z 31,z 32]

def place (z : Fin 33 → ℤ) : Box := ⟨center z,slot,radius⟩

def Near (y : V 33) := ∀ i, |scaled (target i) - y i| ≤ scaled eta

def Reaches (z : Fin 33 → ℤ) :=
  ∀ y : V 33, Near y → ∃ w : V 33, ‖w‖ ≤ scaled radius ∧ ∀ i, chart (par (place z) w) i = y i

theorem roots (d : Box) (target : Fin 33 → ℤ) (eta eb rb lb : ℤ)
    (rnum : Fin 33 → Fin 33 → ℤ) (fc : Fin 33 → I) (ji : RI 33)
    (hrad : 0 ≤ d.radius) (heta : 0 ≤ eta) (he : 0 ≤ eb) (hrb : 0 ≤ rb)
    (hl : 0 ≤ lb) (hL : lb < scale) (room : eb*scale+rb*eta+lb*d.radius ≤ d.radius*scale)
    (hcenter : ∀ i, chart (cp d) i = fc i)
    (hjac : ∀ i, (chart (inputJet d) i).slope = ji i)
    (boundJ : ∀ i, rowBound (errI (fun k j=>I.point (rnum k j)) ji i) ≤ lb)
    (boundC : ∀ i, (dotI (fun j=>I.point (rnum i j)) (fun j=>fc j + -(I.point (target j)))).bound ≤ eb)
    (boundR : ∀ i, rowBound (fun j=>I.point (rnum i j)) ≤ rb)
    (y : V 33) (near : ∀ i, |scaled (target i) - y i| ≤ scaled eta) :
    ∃ w : V 33, ‖w‖ ≤ scaled d.radius ∧ ∀ i, chart (par d w) i = y i := by
  let base (i : Fin 33) := scaled (target i)
  let R (i j : Fin 33) := scaled (rnum i j)
  have hh := roots_of_raw (fun w=>chart (par d w)) base (fun i => (chart (inputJet d) i).val)
    (fun j=>fc j + -(I.point (target j))) (fun k j=>I.point (rnum k j)) ji R
    d.radius eta eb rb lb hrad heta he hrb hl hL room (fun i j=>I.mem_point _)
  have hf (i) : Covers {x : V 33 | ‖x‖ ≤ scaled d.radius}
      (⟨(chart (inputJet d) i).val,ji i⟩ : Jet 33) (fun x => chart (par d x) i) := by
    rw [← hjac]
    have eq : {x : V 33 | ‖x‖ ≤ scaled d.radius} = domain d := by
      ext x
      change ‖x‖ ≤ scaled d.radius ↔ ∀ j, |x j| ≤ scaled d.radius
      have hn : 0 ≤ scaled d.radius := div_nonneg (by exact_mod_cast hrad) I.scale_pos.le
      simpa only [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg (x := x) hn)
    have pack (z : Jet 33) : (⟨z.val,z.slope⟩ : Jet 33) = z := rfl
    rw [eq,pack]
    exact system_cover d i
  have hc (i : Fin 33) : (fc i + -(I.point (target i))).Mem (chart (par d 0) i - base i) := by
    rw [←hcenter]
    exact (system_center d i).add (I.mem_point _).neg
  obtain ⟨w,hw,heq⟩ := hh hf hc boundJ boundC boundR y near
  exact ⟨w,hw,congrFun heq⟩

end MultiplicationBudget.BBoxes
