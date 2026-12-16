import SixSwitch

/-!
The finite part of the four-port substitution. Stub ends are 16,17,18,19
in the local circle order. The only links with the rest of the graph are
through these stubs. There may be one exceptional internal colour, at
edge 3 or 4. The global plane drawing argument is in bundle/conflicts.md.
-/
namespace FourPorts
open SixSwitch

def ports : List Nat := [0,13,1,15]
def selected (z : Nat) := (List.range 4).filter fun i => z.testBit i
def rows (z : Nat) := (List.range 8).filter fun i =>
  !((i == 0 && z.testBit 0) || (i == 1 && z.testBit 2))
def cols (z : Nat) := (List.range 8).filter fun i =>
  !((i == 5 && z.testBit 1) || (i == 7 && z.testBit 3))
def attach (z : Nat) (m : List Nat) := m ++ (selected z).map (24 + ·)

theorem lengths {r c m : List Nat} (h : Fills r c m) : r.length = c.length := by
  induction h with
  | done => rfl
  | @step e x rs cs _ _ hcol _ ih =>
    have small := List.length_erase_of_mem hcol
    have pos := List.length_pos_of_mem hcol
    simp only [List.length_cons]
    omega

def states (z : Nat) :=
  if (rows z).length == (cols z).length then
    (fields (rows z) (cols z)).map (attach z)
  else []

def allStates := (List.range 16).flatMap states

theorem includes {z : Nat} (hz : z < 16) {m : List Nat}
    (hf : Fills (rows z) (cols z) m) : attach z m ∈ allStates := by
  apply List.mem_flatMap.mpr
  refine ⟨z, List.mem_range.mpr hz, ?_⟩
  have len := lengths hf
  simp only [states, len, beq_self_eq_true, ↓reduceIte]
  exact List.mem_map.mpr ⟨m, enumerated hf, rfl⟩

def lo (i : Nat) := if i < 24 then row i else ports[i-24]?.getD 0
def hi (i : Nat) := if i < 24 then 8 + col i else 16 + (i - 24)
def cross (i j : Nat) : Bool :=
  (lo i < lo j && lo j < hi i && hi i < hi j) ||
  (lo j < lo i && lo i < hi j && hi j < hi i)

def crossingCount : List Nat → Nat
  | [] => 0
  | e :: t => (t.filter (cross e)).length + crossingCount t

/-- Value 24 means no exceptional colour. -/
def labelled (a : Nat) (s t : List Nat) :=
  improves s t && ((s.contains a) == (t.contains a))

def coefficients : Nat → List Nat
  | 3 => [0,3,4,5,6,10,11,12,16,18,20,21,26,27]
  | 4 => [1,5,10,11,12,15,19,20,26,27]
  | _ => [0,1,4,5,6,10,11,12,16,19,20,21,26,27]

def affine (a : Nat) (m : List Nat) :=
  (m.filter (coefficients a).contains).length % 2

def changes (a : Nat) (m : List Nat) (q : List Nat × List Nat) :=
  contains m q.1 && ((q.1.contains a) == (q.2.contains a))

def test (a : Nat) (m : List Nat) :=
  (crossingCount m % 2 == affine a m) || trades.any (changes a m)

set_option maxRecDepth 3000
set_option maxHeartbeats 2400000

theorem checked : [24,3,4].all (fun a => allStates.all (test a)) = true := by
  decide +kernel

theorem portsSign {a z : Nat} (colour : a ∈ [24,3,4]) (hz : z < 16)
    {m : List Nat} (hf : Fills (rows z) (cols z) m)
    (opt : ∀ s t, labelled a s t = true → contains (attach z m) s = false) :
    crossingCount (attach z m) % 2 = affine a (attach z m) := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp checked a colour) _ (includes hz hf)
  simp only [test, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at cert
  rcases cert with good | ⟨q, hq, fail⟩
  · exact good
  · obtain ⟨used, same⟩ := Bool.and_eq_true _ _ |>.mp fail
    have cheaper : labelled a q.1 q.2 = true := by
      exact (Bool.and_eq_true _ _).mpr ⟨List.all_eq_true.mp allImprove q hq, same⟩
    have contra := opt _ _ cheaper
    simp [contra] at used

end FourPorts

#print axioms FourPorts.lengths
#print axioms FourPorts.includes
#print axioms FourPorts.checked
#print axioms FourPorts.portsSign
