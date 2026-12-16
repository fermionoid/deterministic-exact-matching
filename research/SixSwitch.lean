import Init

/-!
An explicit ternary exchange certificate for the 8 by 8 block.
Rows and columns are numbered locally from 0. A complete state uses all
rows and columns. The other state omits row 0 and column 7. Both ports
lie at the extreme ends of the vertex order, rows before columns.

No external solver, native_decide or supplied decision oracle is used.
-/

namespace SixSwitch

def row (e : Nat) := e / 3
def col (e : Nat) := (row e + (if e % 3 == 2 then 3 else e % 3)) % 8
def choices (r : Nat) := [3*r, 3*r+1, 3*r+2]
def price (e : Nat) :=
  let d := 8 + col e - row e
  d * (16-d)
def cost (s : List Nat) := (s.map price).sum

/-- An ordered matching fills exactly the remaining columns. -/
inductive Fills : List Nat → List Nat → List Nat → Prop
  | done : Fills [] [] []
  | step {e r rs cs m} : e ∈ choices r → col e ∈ cs →
      Fills rs (cs.erase (col e)) m → Fills (r :: rs) cs (e :: m)

def fields : List Nat → List Nat → List (List Nat)
  | [], cs => if cs.isEmpty then [[]] else []
  | r :: rs, cs => (choices r).flatMap fun e =>
      if col e ∈ cs then (fields rs (cs.erase (col e))).map (e :: ·) else []

theorem enumerated {rs cs m : List Nat} (h : Fills rs cs m) :
    m ∈ fields rs cs := by
  induction h with
  | done => simp [fields]
  | @step e r rs cs m choice member _ ih =>
    rw [fields, List.mem_flatMap]
    exact ⟨e, choice, by rw [ite_eq_left member]; exact List.mem_map.mpr ⟨m, ih, rfl⟩⟩

def full := fields (List.range 8) (List.range 8)
def free := fields (List.range 8).tail (List.range 7)

def legal (m : List Nat) :=
  Fills (List.range 8) (List.range 8) m ∨
  Fills (List.range 8).tail (List.range 7) m

/-- The rows stay fixed and the three different columns rotate. -/
def improves (s t : List Nat) : Bool :=
  let a := s.map col
  let b := t.map col
  s.length == 3 && t.length == 3 &&
  (s ++ t).all (fun e => e < 24) &&
  (s.map row) == (t.map row) &&
  decide (s.map row).Nodup && decide a.Nodup &&
  (b == a.rotateLeft 1 || b == a.rotateLeft 2) &&
  decide (cost t < cost s)

def trades : List (List Nat × List Nat) := [
  ([0,3,23], [1,4,22]),     ([0,7,15], [2,8,17]),
  ([0,7,23], [2,6,22]),     ([0,9,16], [2,11,17]),
  ([0,20,21], [1,19,22]),   ([1,4,7], [2,3,6]),
  ([1,9,18], [2,11,20]),    ([3,10,18], [5,11,20]),
  ([3,12,19], [5,14,20]),   ([4,7,10], [5,6,9]),
  ([4,12,21], [5,14,23]),   ([6,13,21], [8,14,23]),
  ([6,15,22], [8,17,23]),   ([7,10,13], [8,9,12]),
  ([10,13,16], [11,12,15]), ([13,16,19], [14,15,18]),
  ([13,17,21], [14,15,22]), ([17,18,21], [16,19,22])]

def contains (m s : List Nat) := s.all fun e => m.contains e
def stable (m : List Nat) := !(trades.any fun q => contains m q.1)

/-- For increasing rows a crossing is an increasing pair of columns. -/
def crossings : List Nat → Nat
  | [] => 0
  | e :: t => (t.filter fun f => col e < col f).length + crossings t

def bit (m : List Nat) := crossings m % 2
def support := [0,3,7,8,9,13,14,16,20,21]
def linear (m : List Nat) := (m.filter support.contains).length % 2

set_option maxRecDepth 2000
set_option maxHeartbeats 1200000

theorem allImprove : trades.all (fun q => improves q.1 q.2) = true := by
  decide +kernel

theorem counts : full.length = 33 ∧ free.length = 8 ∧
    (full.filter stable).length = 5 ∧ (free.filter stable).length = 5 := by
  decide +kernel

theorem checkSigns :
    (full ++ free).all (fun m => !stable m || bit m == linear m) = true := by
  decide +kernel

/-- Any locally unimprovable state has this explicit linear sign bit. -/
theorem sixSwitch (m : List Nat) (h : legal m)
    (opt : ∀ s t, improves s t = true → contains m s = false) :
    bit m = linear m := by
  have mem : m ∈ full ++ free := by
    rcases h with h | h
    · exact List.mem_append_left _ (enumerated h)
    · exact List.mem_append_right _ (enumerated h)
  have ok : stable m = true := by
    simp only [stable, Bool.not_eq_true', List.any_eq_false]
    intro q hq
    simp [opt _ q.2 (List.all_eq_true.mp allImprove q hq)]
  have good := List.all_eq_true.mp checkSigns m mem
  simpa [ok] using good

theorem realStates {rs cs m : List Nat} (h : m ∈ fields rs cs) :
    Fills rs cs m := by
  induction rs generalizing cs m with
  | nil =>
    cases cs with
    | nil =>
      simp [fields] at h
      subst m
      exact .done
    | cons => simp [fields] at h
  | cons r rs ih =>
    rw [fields, List.mem_flatMap] at h
    obtain ⟨e, step, rest⟩ := h
    split at rest
    next avail =>
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp rest
      exact .step step avail (ih ht)
    next => simp at rest

/-- Every edge occurs in an even number of these six states. The sum of
their crossing parities is odd. Even a constant bit cannot repair this. -/
theorem noAffine (a : Nat → Nat) (b : Nat) :
    ¬ (∀ m, Fills (List.range 8) (List.range 8) m →
      bit m = (b + (m.map a).sum) % 2) := by
  intro h
  have h0 := h [0,3,6,9,12,15,18,21] (realStates (by decide +kernel))
  have s0 : bit [0,3,6,9,12,15,18,21] = 0 := by decide +kernel
  rw [s0] at h0
  have h1 := h [0,3,7,10,13,16,19,23] (realStates (by decide +kernel))
  have s1 : bit [0,3,7,10,13,16,19,23] = 1 := by decide +kernel
  rw [s1] at h1
  have h2 := h [0,3,7,10,14,15,18,23] (realStates (by decide +kernel))
  have s2 : bit [0,3,7,10,14,15,18,23] = 1 := by decide +kernel
  rw [s2] at h2
  have h3 := h [0,3,7,11,12,15,19,23] (realStates (by decide +kernel))
  have s3 : bit [0,3,7,11,12,15,19,23] = 1 := by decide +kernel
  rw [s3] at h3
  have h4 := h [0,5,6,9,13,16,20,21] (realStates (by decide +kernel))
  have s4 : bit [0,5,6,9,13,16,20,21] = 1 := by decide +kernel
  rw [s4] at h4
  have h5 := h [0,5,7,11,14,15,20,23] (realStates (by decide +kernel))
  have s5 : bit [0,5,7,11,14,15,20,23] = 1 := by decide +kernel
  rw [s5] at h5
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0 h1 h2 h3 h4 h5
  omega

end SixSwitch

#print axioms SixSwitch.enumerated
#print axioms SixSwitch.allImprove
#print axioms SixSwitch.counts
#print axioms SixSwitch.checkSigns
#print axioms SixSwitch.sixSwitch
#print axioms SixSwitch.realStates
#print axioms SixSwitch.noAffine
