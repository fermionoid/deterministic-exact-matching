import Separator.Exposure

/-! Matching restrictions, joining pieces, and a first entrance into a set. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

theorem disjointSize {G : Graph V} (A B : V → Prop)
    (dis : ∀ i, A i → ¬B i) (cover : ∀ i, A i ∨ B i) :
    size G A + size G B = G.vs.length := by
  rw [← addSize (C:=fun _ => True) (by grind) dis]
  simp [size,mass]

theorem shrinkSize {G : Graph V} {A B : V → Prop} (sub : ∀ i, A i → B i)
    {i : V} (hi : B i) (lo : ¬A i) :
    size G A < size G B := by
  have h := splitSize G B A
  have s : size G A ≤ size G (fun i => B i ∧ A i) :=
    subSize (by intro u hu; exact ⟨sub u hu, hu⟩)
  have pos := posSize G (A:=fun i=>B i ∧ ¬A i) (i:=i) ⟨hi,lo⟩
  omega

theorem countTwo {G : Graph V} {x y : V} (ne : x ≠ y) :
    size G (fun i => i = x ∨ i = y) = 2 := by
  have h := addSize (G:=G) (A:=fun i=>i=x) (B:=fun i=>i=y)
    (C:=fun i=>i=x ∨ i=y) (by grind) (by grind)
  rw [singleton,singleton] at h
  exact h

def part (p : V → V) (C : V → Prop) (i : V) :=
  if C i ∧ C (p i) then p i else i

theorem partLegal {G : Graph V} {p : V → V} (hp : Legal G p) (C : V → Prop) :
    Legal G (part p C) := by
  have back := hp.1
  unfold CliqueCompletion.Inv at back
  constructor
  · intro i
    unfold part
    grind
  · intro i
    have := hp.2 i
    unfold part
    grind

def Fits (p : V → V) (C : V → Prop) := ∀ i, C i → p i ≠ i ∧ C (p i)

def Feasible (G : Graph V) (C : V → Prop) :=
  ∃ p, Legal G p ∧ Fits p C

theorem stable_of_fits {p : V → V} {C : V → Prop} (hp : Inv p)
    (ok : Fits p C) : Stable C p := by
  intro i
  refine ⟨?_, fun hi => (ok i hi).2⟩
  intro h
  have := (ok (p i) h).2
  rwa [hp i] at this

theorem partStable (p : V → V) (C : V → Prop) : Stable C (part p C) := by
  intro i
  unfold part
  grind

theorem part_outside (p : V → V) (C : V → Prop) (i : V) (n : ¬C i) :
    part p C i = i := by simp [part,n]

variable [DecidableEq V]
theorem partCheap (G : Graph V) (b : V → V) (C : V → Prop) :
    cost G b (part b C) = 0 := by
  rw [← base_zero G b]
  apply changeTotal
  intro i _
  unfold charge part
  split <;> simp

theorem pickBound (G : Graph V) (b p q : V → V) (C : V → Prop) :
    cost G b (pick C p q) ≤ cost G b p + size G C := by
  unfold cost costOn size mass
  change total G.vs (charge b (pick C p q)) ≤ total G.vs (charge b p) + _
  rw [←addTotal]
  apply lessTotal
  intro i _
  by_cases h : C i
  · rw [yes h]
    unfold charge
    split <;> omega
  · simp [charge,pick_no h,h]

/-- If a set of holes is fillable, adding its prescribed matching uses at
most one additional incidence charge for each vertex of the set. -/
theorem fill {G : Graph V} {p : V → V} (b : V → V) (hp : Legal G p)
    {C : V → Prop} (holes : ∀ i, C i → p i = i) (ok : Feasible G C) :
    ∃ q, Legal G q ∧ cost G b q ≤ cost G b p + size G C ∧
     ∀ i, q i = i ↔ p i = i ∧ ¬ C i := by
  obtain ⟨u,hu,fit⟩ := ok
  have stable : Stable C p := by
    intro i
    have := hp.1 i
    grind
  have c := (pick_ok hp hu stable (stable_of_fits hu.1 fit)).1
  refine ⟨_, c, pickBound G b p u C, ?_⟩
  intro i
  by_cases h : C i
  · rw [pick_yes h]; exact iff_of_false (fit i h).1 (fun g => g.2 h)
  · simp [pick_no h,h]

/-- For a set of whole base pairs not containing either root, a cheap
exposure at v in the set gives a matching reaching some entrance z while
leaving every other member of that set exposed. -/
theorem entrance {G : Graph V} {b : V → V} {r s : V}
    (hb : Legal G b) (bb : Pair b r s)
    {Z : V → Prop} (closed : Stable Z b) (nr : ¬ Z r) (ns : ¬ Z s)
    {v : V} (vz : Z v) {p : V → V} (ep : Exposes G r s v p) :
    ∃ q z a, Legal G q ∧ Z z ∧ (a = r ∨ a = s) ∧ cost G b q ≤ cost G b p ∧
      ∀ i, q i = i ↔ i = a ∨ (Z i ∧ i ≠ z) := by
  obtain ⟨hp,a,ha,va,ends⟩ := ep
  obtain ⟨rs,fix⟩ := bb
  obtain ⟨w,hw,wa⟩ : ∃ w, (w = r ∨ w = s) ∧ w ≠ a := by
    rcases ha with h|h
    · exact ⟨s,.inr rfl,by grind⟩
    · exact ⟨r,.inl rfl,by grind⟩
  let U := fun i => ¬ Z i
  have holes (i : V) : part b U i = i ↔ (i = a ∨ i = w ∨ Z i) := by
    have := closed i
    unfold part U
    grind
  obtain ⟨z,q,j,_,wz,_,hz,uniq,hq,_,c,_,_,fq,_⟩ :=
    move (partLegal hb U) hp b w ((holes w).mpr (by grind))
      (by grind) (fun _ => False) id (by intro; rfl) (by intro; rfl)
  have az : Z z := by grind
  rw [partCheap] at c
  refine ⟨q,z,a,hq,az,ha,by omega,?_⟩
  intro i
  specialize fq i
  grind

end
end Separator
