import Std

/-!
An exact separating functional on integer inputs for a restricted dictionary of
two-hidden-layer ReLU gates. Input dimension is seven. Coordinates may be freely
relabeled; distinct gates can use different anchors. The result concerns this
dictionary, not arbitrary two-hidden-layer networks.
-/
namespace Max7

abbrev Index := Fin 7
abbrev Input := Index → Int
abbrev Feature := Input → Int

def indices : List Index := [0, 1, 2, 3, 4, 5, 6]

def sumOver {α : Type} (xs : List α) (f : α → Int) : Int :=
  (xs.map f).sum

private theorem sumOver_perm {α : Type} {xs ys : List α}
    (h : xs.Perm ys) (f : α → Int) : sumOver xs f = sumOver ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp_all [sumOver]
  | swap a b xs => simp [sumOver, Int.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

structure Relabel where
  image : Index → Index
  inj : ∀ {i j}, image i = image j → i = j
  perm : (indices.map image).Perm indices

private theorem sum_relabel (p : Relabel) (f : Index → Int) :
    sumOver indices (fun i => f (p.image i)) = sumOver indices f := by
  simpa [sumOver, List.map_map, Function.comp_def] using sumOver_perm p.perm f

def ordered (f : Index → Index → Int) : Int :=
  sumOver indices fun i => sumOver indices fun j => if i = j then 0 else f i j

private theorem ordered_relabel (p : Relabel) (f : Index → Index → Int) :
    ordered (fun i j => f (p.image i) (p.image j)) = ordered f := by
  have eqv (i j : Index) : p.image i = p.image j ↔ i = j :=
    ⟨p.inj, congrArg p.image⟩
  unfold ordered
  calc
    _ = sumOver indices (fun i => sumOver indices (fun j =>
          if p.image i = p.image j then 0 else f (p.image i) (p.image j))) := by
            simp only [eqv]
    _ = sumOver indices (fun i => sumOver indices (fun j =>
          if p.image i = j then 0 else f (p.image i) j)) := by
            apply congrArg (sumOver indices)
            funext i
            exact sum_relabel p (fun j => if p.image i = j then 0 else f (p.image i) j)
    _ = _ := sum_relabel p (fun i => sumOver indices fun j =>
                              if i = j then 0 else f i j)

def spike (i : Index) (v : Int) : Input := fun j => if j = i then v else 0
def upDown (i j : Index) : Input := fun k => spike i 1 k + spike j (-1) k
def downDown (i j : Index) : Input := fun k => spike i (-1) k + spike j (-1) k
def relabel (p : Relabel) (f : Feature) : Feature := fun x => f (fun i => x (p.image i))

-- Ordered negative pairs have been counted twice, avoiding division by two.
def separator (f : Feature) : Int :=
  2 * ordered (fun i j => f (upDown i j)) - ordered (fun i j => f (downDown i j))
  - 4 * sumOver indices (fun i => f (spike i (-1)))
  - 10 * sumOver indices (fun i => f (spike i 1))
  - 6 * f (fun _ => 1) + 62 * f (fun _ => 0)

private theorem separator_relabel (p : Relabel) (f : Feature) :
    separator (relabel p f) = separator f := by
  have hsp (i : Index) (v : Int) :
      (fun k => spike (p.image i) v (p.image k)) = spike i v := by
    funext k
    simp only [spike, show p.image k = p.image i ↔ k = i from ⟨p.inj, congrArg _⟩]
  have hu (i j : Index) :
      (fun k => upDown (p.image i) (p.image j) (p.image k)) = upDown i j := by
    funext k
    unfold upDown
    rw [congrFun (hsp i 1) k, congrFun (hsp j (-1)) k]
  have hd (i j : Index) :
      (fun k => downDown (p.image i) (p.image j) (p.image k)) = downDown i j := by
    funext k
    unfold downDown
    rw [congrFun (hsp i (-1)) k, congrFun (hsp j (-1)) k]
  have s (v : Int) : sumOver indices (fun i => relabel p f (spike i v))
      = sumOver indices (fun i => f (spike i v)) := by
    rw [← sum_relabel p (fun i => relabel p f (spike i v))]
    simp only [relabel, hsp]
  have u : ordered (fun i j => relabel p f (upDown i j)) = ordered (fun i j => f (upDown i j)) := by
    rw [← ordered_relabel p (fun i j => relabel p f (upDown i j))]
    simp only [relabel, hu]
  have d : ordered (fun i j => relabel p f (downDown i j)) = ordered (fun i j => f (downDown i j)) := by
    rw [← ordered_relabel p (fun i j => relabel p f (downDown i j))]
    simp only [relabel, hd]
  unfold separator
  rw [u, d, s, s]
  rfl

def margin (x : Input) (j : Index) : Int := max 0 (x j - x 0)
def competitors : List Index := [2, 3, 4, 5, 6]
def baseGate (k : Fin 6) : Feature := fun x =>
  max 0 (margin x 1 - sumOver (competitors.take k.val) (margin x))
def maximum : Feature := fun x => indices.foldl (fun acc i => max acc (x i)) (x 0)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem gate_values : ∀ k : Fin 6, separator (baseGate k) = 0 := by decide

private theorem coordinate_values : ∀ i : Index, separator (fun x => x i) = 0 := by decide
private theorem unit_value : separator (fun _ => 1) = 0 := by decide
theorem maximum_value : separator maximum = 8 := by decide

private theorem sumOver_add {α : Type} (xs : List α) (f g : α → Int) :
    sumOver xs (fun x => f x + g x) = sumOver xs f + sumOver xs g := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change (f x + g x) + sumOver xs (fun x => f x + g x) =
      (f x + sumOver xs f) + (g x + sumOver xs g)
    rw [ih]
    omega

private theorem sumOver_mul {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    sumOver xs (fun x => c * f x) = c * sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons x xs ih =>
    change c * f x + sumOver xs (fun x => c * f x) = c * (f x + sumOver xs f)
    rw [ih, Int.mul_add]

private theorem ordered_add (f g : Index → Index → Int) :
    ordered (fun i j => f i j + g i j) = ordered f + ordered g := by
  have h (i j : Index) : (if i = j then 0 else f i j + g i j) =
      (if i = j then 0 else f i j) + (if i = j then 0 else g i j) := by
    split <;> simp_all
  simp only [ordered, h, sumOver_add]

private theorem ordered_mul (c : Int) (f : Index → Index → Int) :
    ordered (fun i j => c * f i j) = c * ordered f := by
  have h (i j : Index) : (if i = j then 0 else c * f i j) =
      c * (if i = j then 0 else f i j) := by split <;> simp_all
  simp only [ordered, h, sumOver_mul]

private theorem separator_add (f g : Feature) :
    separator (fun x => f x + g x) = separator f + separator g := by
  simp only [separator, ordered_add, sumOver_add]
  omega

private theorem separator_mul (c : Int) (f : Feature) :
    separator (fun x => c * f x) = c * separator f := by
  simp only [separator, ordered_mul, sumOver_mul, Int.mul_add, Int.mul_sub]
  simp only [Int.mul_left_comm]

/-- Integer output combinations of an affine part and independently relabeled
anchor gates, with five available competitors and any competitor subset. -/
inductive AnchoredSpan : Feature → Prop where
  | one : AnchoredSpan (fun _ => 1)
  | coord (i : Index) : AnchoredSpan (fun x => x i)
  | gate (p : Relabel) (k : Fin 6) : AnchoredSpan (relabel p (baseGate k))
  | add {f g} : AnchoredSpan f → AnchoredSpan g → AnchoredSpan (fun x => f x + g x)
  | scale (c : Int) {f} : AnchoredSpan f → AnchoredSpan (fun x => c * f x)

theorem separator_vanishes {f : Feature} (hf : AnchoredSpan f) : separator f = 0 := by
  induction hf with
  | one => exact unit_value
  | coord i => exact coordinate_values i
  | gate p k => rw [separator_relabel, gate_values k]
  | add _ _ hf hg => rw [separator_add, hf, hg]; decide
  | scale c _ h => rw [separator_mul, h, Int.mul_zero]

/-- No nonzero integer multiple of seven-input MAX admits this architecture,
even if equality is only required at integer inputs. -/
theorem no_nonzero_multiple (c : Int) (hc : c ≠ 0) :
    ¬ AnchoredSpan (fun x => c * maximum x) := by
  intro h
  have eq := separator_vanishes h
  rw [separator_mul, maximum_value] at eq
  omega

/-- Permute so that coordinate j+1 is the candidate, after placing
coordinates 1,...,j into the first j competitor slots. -/
private def priorityIndex (j : Fin 6) (i : Index) : Index :=
  if i = 0 then 0
  else if i = 1 then ⟨j.val + 1, by omega⟩
  else if i.val ≤ j.val + 1 then ⟨i.val - 1, by omega⟩ else i

private theorem priorityInj : ∀ (j : Fin 6) (a b : Index),
    priorityIndex j a = priorityIndex j b → a = b := by decide
private theorem priorityPerm : ∀ j : Fin 6, (indices.map (priorityIndex j)).Perm indices := by decide
private def priorityRelabel (j : Fin 6) : Relabel := {
  image := priorityIndex j
  inj := fun {_ _} => priorityInj j _ _
  perm := priorityPerm j
}

private def allSizes : List (Fin 6) := [0, 1, 2, 3, 4, 5]
def priorityNet : Feature := fun x =>
  x 0 + sumOver allSizes (fun k => relabel (priorityRelabel k) (baseGate k) x)

private theorem sum_in_span {α : Type} (xs : List α) (fs : α → Feature)
    (hs : ∀ a, AnchoredSpan (fs a)) :
    AnchoredSpan (fun x => sumOver xs (fun a => fs a x)) := by
  induction xs with
  | nil => simpa [sumOver] using AnchoredSpan.scale 0 AnchoredSpan.one
  | cons a xs ih => exact AnchoredSpan.add (hs a) ih

theorem priorityNet_in_span : AnchoredSpan priorityNet :=
  AnchoredSpan.add (.coord 0) (sum_in_span allSizes _ (fun k => .gate (priorityRelabel k) k))

/-- On a Boolean input, the first candidate above the anchor contributes the
entire positive gap. All later candidates contribute zero. -/
def bits (mask : Fin 128) : Input := fun i => if mask.val.testBit i.val then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem priorityNet_binary : ∀ mask : Fin 128, priorityNet (bits mask) = maximum (bits mask) := by
  decide

/-- Doubling just one competitor is a legal change to an integer ReLU network,
and our separating functional detects the resulting feature. -/
def heavyCompetitor : Feature := fun x => max 0 (margin x 1 - 2 * margin x 2)
theorem heavy_value : separator heavyCompetitor = -2 := by decide
theorem heavy_not_in_span : ¬ AnchoredSpan heavyCompetitor := by
  intro h
  have := separator_vanishes h
  rw [heavy_value] at this
  omega

#print axioms no_nonzero_multiple
#print axioms priorityNet_binary
#print axioms heavy_not_in_span
end Max7
