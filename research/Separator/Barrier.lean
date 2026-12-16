import Separator.Main

/-! An elementary deficiency-to-odd-parts argument. No matching theorem is
assumed. We enlarge a barrier until every remaining vertex can be exposed
in a maximum matching, and then use alternating exchange. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

def EvenNat (i : Nat) := ∃ k, i = 2*k
def OddNat (i : Nat) := ∃ k, i = 2*k+1

theorem pairedEven (G : Graph V) (p : V → V) (inv : Inv p)
    (A : V → Prop) (ok : Fits p A) : EvenNat (size G A) := by
  by_cases h : ∃ x, A x
  case neg =>
    have eq : A = fun _ => False := by
      funext i
      exact propext (iff_of_false (fun g => h ⟨_,g⟩) id)
    exact ⟨0, by simp [size,mass,eq]⟩
  obtain ⟨x,hx⟩ := h
  obtain ⟨neq,ax⟩ := ok x hx
  let R := fun i => A i ∧ i ≠ x ∧ i ≠ p x
  have small := shrinkSize (G:=G) (A:=R) (B:=A) (fun _ h => h.1) hx (by simp [R])
  have fit : Fits p R := by
    intro i hi
    have := ok i hi.1
    have h1 := inv x
    have h2 := inv i
    unfold R at *
    grind
  obtain ⟨k,hk⟩ := pairedEven G p inv R fit
  have count := addSize (G:=G) (C:=A) (A:=R) (B:=fun i => i=p x ∨ i=x)
      (by unfold R; grind) (by unfold R; grind)
  rw [countTwo neq] at count
  exact ⟨k+1, by omega⟩
termination_by size G A

def Resident (G : Graph V) (D : V → Prop) (p : V → V) :=
  Legal G p ∧ ∀ i, ¬D i → p i = i

def Best (G : Graph V) (D : V → Prop) (p : V → V) :=
  Resident G D p ∧ ∀ q, Legal G q → holes G p D ≤ holes G q D

def Exposable (G : Graph V) (D : V → Prop) (i : V) :=
  ∃ p, Best G D p ∧ p i = i

def Loose (G : Graph V) (D : V → Prop) := ∀ i, D i → Exposable G D i

theorem residentStable {G : Graph V} {D : V → Prop} {p : V → V}
    (h : Resident G D p) : Stable D p := by
  obtain ⟨h1,h2⟩ := h
  intro i
  have := h1.1 i
  grind

theorem residentFix {G : Graph V} {D : V → Prop} {p : V → V}
    (h : Resident G D p) : part p D = p := by
  funext i
  have := residentStable h i
  have := h.2 i
  unfold part
  grind

theorem residentCount {G : Graph V} {D : V → Prop} {p : V → V}
    (h : Resident G D p) : holes G p D = size G (fun i => D i ∧ p i = i) := by
  unfold holes
  rw [residentFix h]

theorem parityHoles {G : Graph V} {D : V → Prop} {p : V → V}
    (h : Resident G D p) : ∃ k, size G D = holes G p D + 2*k := by
  let U := fun i => D i ∧ p i ≠ i
  have fit : Fits p U := by
    intro i hi
    have := residentStable h i
    have := h.1.1 i
    unfold U at *
    grind
  obtain ⟨k,hk⟩ := pairedEven G p h.1.1 U fit
  have h0 := splitSize G D (fun i => p i = i)
  rw [residentCount h]
  exact ⟨k, by rw [←hk]; exact h0⟩

theorem bestExists (G : Graph V) (D : V → Prop) : ∃ p, Best G D p := by
  have idOK : Legal G id := ⟨fun _ => rfl,fun _ => .inl rfl⟩
  obtain ⟨k,⟨q,hq,eq⟩,lo⟩ := leastNat (fun k => ∃ q, Legal G q ∧ holes G q D = k)
    (n:=holes G id D) ⟨id,idOK,rfl⟩
  have r : Resident G D (part q D) := ⟨partLegal hq D,fun i hi => part_outside q D i hi⟩
  refine ⟨part q D,r,?_⟩
  intro p hp
  have h := lo _ ⟨p,hp,rfl⟩
  rw [residentCount r]
  change holes G q D ≤ _
  omega

theorem removeCovered {G : Graph V} {D : V → Prop} {p : V → V}
    (pm : Best G D p) {x : V} (dx : D x) (covered : ¬Exposable G D x)
    {q : V → V} (qm : Best G (fun i => D i ∧ i ≠ x) q) :
    holes G p D + 1 ≤ holes G q (fun i => D i ∧ i ≠ x) := by
  have h := qm.1.2 x (by simp)
  have rd : Resident G D q := ⟨qm.1.1,fun i hi => qm.1.2 _ (by simp [hi])⟩
  have lt : holes G p D < holes G q D := by
    apply Nat.lt_of_not_ge
    intro ge
    exact covered ⟨q,⟨rd,fun f hf => Nat.le_trans ge (pm.2 f hf)⟩,h⟩
  obtain ⟨k,pk⟩ := parityHoles pm.1
  obtain ⟨m,qm'⟩ := parityHoles rd
  have eq : holes G q D = holes G q (fun i => D i ∧ i ≠ x) + 1 := by
    rw [residentCount rd,residentCount qm.1,←singleton G x]
    apply addSize
    · grind
    · grind
  omega

theorem findLoose (G : Graph V) (D : V → Prop) {p : V → V} (pm : Best G D p) :
    ∃ R q, (∀ i, R i → D i) ∧ Best G R q ∧ Loose G R ∧
      holes G p D + size G D ≤ holes G q R + size G R := by
  by_cases h : Loose G D
  · exact ⟨D,p,fun _ g => g,pm,h,Nat.le_refl _⟩
  obtain ⟨x,dx,notFree⟩ : ∃ i, D i ∧ ¬Exposable G D i := by
    apply Classical.byContradiction
    intro no
    exact h (fun i di => Classical.byContradiction (fun ne => no ⟨i,di,ne⟩))
  let Y := fun i => D i ∧ i ≠ x
  have sg : size G D = size G Y + 1 := by
    rw [←singleton G x]
    apply addSize
    · unfold Y; grind
    · unfold Y; grind
  obtain ⟨f,best⟩ := bestExists G Y
  have gain : holes G p D + 1 ≤ holes G f Y := removeCovered pm dx notFree best
  obtain ⟨R,q,sub,ok,all,cnt⟩ := findLoose G Y best
  exact ⟨R,q,fun i h => (sub i h).1,ok,all,by omega⟩
termination_by size G D
decreasing_by change size G Y < size G D; omega

end
end Separator
