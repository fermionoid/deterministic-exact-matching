import Recovery.Glue

/-! Represent a supported perfect matching as a zero-one matrix. Subtract a
scaled copy and keep exact accounting at all cuts and costs. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B S T : V → Prop}
  {x y c : V → V → Nat} {p : V → V} {k r : Nat}

def mark (D : V → Prop) (p : V → V) (i j : V) := one (D i ∧ j=p i)

theorem markYes {i : V} (di : D i) (p : V → V) : mark D p i (p i)=1 :=
  yes ⟨di,rfl⟩

theorem markNo {i j : V} (n : j≠p i) : mark D p i j=0 :=
  no (fun h=>n h.2)

theorem markLine (G : Graph V) (D S : V → Prop) (p : V → V) (c : V → Nat)
    {i : V} (di : D i) :
    selected G S (fun j=>mark D p i j*c j) = one (S (p i))*c (p i) := by
  have e : (fun j=>mark D p i j*c j) = fun j=>one (j=p i)*c j := by
    funext j; simp [mark,di]
  rw [e,selectedOne]

theorem markDegree (G : Graph V) (D S : V → Prop) (p : V → V) {i : V} (di : D i) :
    selected G S (mark D p i) = one (S (p i)) := by
  simpa using markLine G D S p (fun _=>1) di

theorem markFrame (G : Graph V) (st : Stable D p) (inv : Inv p)
    (dist : ∀ i, D i → p i ≠ i) : Frame G D 1 (mark D p) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    have := st i
    have := inv i
    have := inv j
    exact congrArg one (propext (by grind))
  · intro i
    exact no (fun h=>dist i h.1 h.2.symm)
  · intro i j h
    by_cases a : D i
    · exact a
    · simp [mark,a] at h
  · intro i di
    rw [markDegree G D D p di,yes ((st i).mpr di)]

theorem markCount (G : Graph V) (sub : Inside S D) (p : V → V) :
    across G (mark D p) S = size G (fun i=>S i ∧ ¬S (p i)) := by
  unfold across
  have h := selectedEq (Z:=S) G (f:=fun i=>selected G (fun j=>¬S j) (mark D p i))
     (g:=fun i=>one (¬S (p i))) (fun i si=>markDegree _ _ _ _ (sub i si))
  rw [h]
  apply changeTotal
  intro i _
  by_cases si : S i <;> simp [si]

theorem markCost (G : Graph V) (st : Stable D p) (c : V → V → Nat) :
    dotOn G D D (mark D p) c = bill G D p c := by
  apply selectedEq
  intro i di
  rw [markLine G D D p (c i) di,yes ((st i).mpr di),Nat.one_mul]

theorem markCutMax (G : Graph V) {S : V → Prop} (sub : Inside S D) (p : V → V) :
    across G (mark D p) S ≤ size G S := by
  rw [markCount G sub]
  exact subSize (fun _ h=>h.1)

theorem markPositive (G : Graph V) (sub : Inside S D) (inv : Inv p)
    (dist : ∀ i, D i → p i ≠ i) (odd : OddNat (size G S)) :
    1 ≤ across G (mark D p) S := by
  rw [markCount G sub]
  by_cases e : ∃ i, S i ∧ ¬S (p i)
  · obtain ⟨i,hi⟩ := e
    exact posSize G hi
  have fit : Fits p S := fun i si=>⟨dist i (sub i si),
    Classical.byContradiction fun g=>e ⟨i,si,g⟩⟩
  obtain ⟨k,h⟩ := pairedEven G p inv S fit
  obtain ⟨l,g⟩ := odd
  omega

variable {s t : Nat} {w : V → V → Nat}

def Difference (s t : Nat) (x y w : V → V → Nat) :=
  ∀ i j, s*x i j = y i j + t*w i j

theorem Difference.line (h : Difference s t x y w) (G : Graph V) (D : V → Prop) (i : V) :
    s*selected G D (x i) = selected G D (y i)+t*selected G D (w i) := by
  rw [←selMul,←selMul,←selectedAdd]
  exact selectedEq G (fun j _=>h i j)

theorem Difference.cut (h : Difference s t x y w) (G : Graph V) (S : V → Prop) :
    s*across G x S = across G y S+t*across G w S := by
  unfold across
  rw [←selMul,←selMul,←selectedAdd]
  exact selectedEq G (fun i _=>h.line G _ i)

theorem Difference.cost (h : Difference s t x y w) (G : Graph V)
    (D : V → Prop) (c : V → V → Nat) :
    s*dotOn G D D x c = dotOn G D D y c+t*dotOn G D D w c := by
  unfold dotOn
  rw [←selMul,←selMul,←selectedAdd]
  apply selectedEq
  intro i _
  rw [←selMul,←selMul,←selectedAdd]
  apply selectedEq
  intro j _
  rw [←Nat.mul_assoc,h i j,Nat.add_mul,Nat.mul_assoc]

theorem Difference.frame (h : Difference s t x y w)
    (old : Frame G D r x) (unit : Frame G D 1 w) (eq : s*r=k+t) :
    Frame G D k y := by
  constructor
  · intro i j
    have a := h i j
    have b := h j i
    rw [old.sym,unit.sym] at b
    omega
  · intro i
    have := h i i
    rw [old.diag,Nat.mul_zero] at this
    omega
  · intro i j e
    apply old.sub i j
    have a := h i j
    by_cases z : x i j=0
    · rw [z,Nat.mul_zero] at a; omega
    · omega
  · intro i di
    have u := h.line G D i
    rw [old.reg i di,unit.reg i di,Nat.mul_one] at u
    omega

theorem Difference.smaller (h : Difference s t x y w)
    {i j : V} (ypos : 0 < y i j) : 0 < x i j := by
  have e := h i j
  by_cases z : x i j=0
  · rw [z,Nat.mul_zero] at e; omega
  omega

end
end Recovery
