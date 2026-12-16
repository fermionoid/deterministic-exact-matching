import Robust.Products

/-! Failure of a repair with three added edges produces two sets with no
edges between them. Work only with distinct neighbors. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def adj (G : Graph V) (x y : V) := x≠y ∧ G.edge x y
theorem adjSym (e : adj G x y) : adj G y x := ⟨Ne.symm e.1,G.sym e.2⟩

def deg (G : Graph V) (x : V) := size G (adj G x)

def Stuck (G : Graph V) (D : V → Prop) (p : V → V) (R : Nat) :=
  ¬∃ q, OnSet G D q ∧ localChanges G D p q ≤ 2*R

theorem notFast (no : ¬Fast G D o R h) :
    ∃ E p x y, Inside E D ∧ size G D ≤ size G E+h ∧
      Two G E p x y ∧ o.ok x y ∧ Stuck G E p R := by
  apply Classical.byContradiction
  intro none
  exact no (fun E sub cost p x y step ok=>
    Classical.byContradiction (fun h=>none ⟨_,_,_,_,sub,cost,step,ok,h⟩))

theorem Two.rev (a : Two G D p x y) : Two G D p y x :=
  ⟨a.legal,a.stable,a.second,a.first,Ne.symm a.distinct,fun i h=>(a.holes i h).trans or_comm⟩

theorem Two.px (a : Two G D p x y) : p x=x := (a.holes x a.first).mpr (.inl rfl)
theorem Two.py (a : Two G D p x y) : p y=y := a.rev.px

theorem Two.close (a : Two G D p x y) (bad : Stuck G D p R) (pos : 1≤R) : ¬G.edge x y := by
  intro e
  have ne := a.distinct
  have h := a.first; have := a.second
  apply bad
  refine ⟨join p x y,⟨joinLegal a.legal ne a.px a.py e,?_⟩,?_⟩
  · intro i di
    have := (a.stable i).mpr di
    have := a.holes i di
    unfold join;grind
  · have cnt : localChanges G D p (join p x y) ≤ size G (fun i=>i=x ∨ i=y) := by
      apply subSize
      intro i hi;have := hi.2; unfold join at *;grind
    rw [countTwo ne] at cnt;omega

variable [DecidableEq V]

theorem Two.openNext (a : Two G D p x y) (dz : D z) (edge : adj G x z) (zy : z≠y) :
    Two G D (pivot p x z) (p z) y := by
  have px := a.px
  have py := a.py
  have dx := a.first
  have dy := a.second
  have xy := a.distinct
  have pz := (a.stable z).mpr dz
  have nz := a.holes z dz
  have inv := a.legal.1
  have ne := edge.1
  unfold CliqueCompletion.Inv at inv
  refine ⟨joinLegal (cutLegal a.legal z) ne (by unfold cut;grind) (by simp [cut]) edge.2,
    ?_,pz,dy,by grind,?_⟩
  · intro i
    have := a.stable i
    unfold pivot join cut;grind
  · intro i di
    have := a.holes i di
    unfold pivot join cut;grind

theorem Two.persist (_a : Two G D p x y) (bad : Stuck G D p (R+1))
    (_dz : D z) (edge : adj G x z) (_zy : z≠y) : Stuck G D (pivot p x z) R := by
  rintro ⟨q,hq,cheap⟩
  have cnt : localChanges G D p q ≤ localChanges G D (pivot p x z) q +
      size G (fun i=> i=x ∨ i=z) := by
    apply unionBound
    intro i e
    by_cases h : i=x ∨ i=z
    · exact .inr h
    refine .inl ⟨e.1,?_⟩
    have := (hq.2 i e.1).1
    have := e.2
    unfold pivot join cut;grind
  rw [countTwo edge.1] at cnt
  exact bad ⟨q,hq,by omega⟩

def outer (G : Graph V) (D : V → Prop) (p : V → V) (x i : V) :=
  D i ∧ adj G x (p i)

theorem Two.outerInfo (a : Two G D p x y) (bad : Stuck G D p (R+1))
    (h : outer G D p x z) :
    z≠x ∧ z≠y ∧ p z≠z ∧ Two G D (pivot p x (p z)) z y ∧
     Stuck G D (pivot p x (p z)) R := by
  have dy : p z≠y := fun e=>a.close bad (by omega) (by rw [←e]; exact h.2.2)
  have n := h.2.1
  have dg := (a.stable z).mpr h.1
  have := a.holes z h.1
  have := a.px;have := a.py
  have step := a.openNext dg h.2 dy
  rw [a.legal.1] at step
  exact ⟨by grind,by grind,by grind,step,a.persist bad dg h.2 dy⟩

theorem Two.noMiddle (a : Two G D p x y) (bad : Stuck G D p 2)
    (h : outer G D p x z) : ¬G.edge z y := by
  obtain ⟨_,_,_,step,st⟩ := a.outerInfo (R:=1) bad h
  exact step.close st (by decide)

theorem Two.noCross (a : Two G D p x y) (bad : Stuck G D p 3) :
    ∀ i j, outer G D p x i → outer G D p y j → ¬adj G i j := by
  intro i j oi oj ed
  obtain ⟨ni,iy,ne,step,st⟩ := a.outerInfo (R:=2) bad oi
  obtain ⟨jy,jx,_,_⟩ := a.rev.outerInfo (R:=2) bad oj
  have same : p i ≠ j := by
    intro eq
    have : G.edge i y := G.sym (by simpa only [←eq,a.legal.1 i] using oj.2.2)
    exact step.close st (by decide) this
  have prev : pivot p x (p i) j=p j := by
    have := a.legal.1 i; have := ed.1
    unfold pivot join cut; grind
  have j' : outer G D (pivot p x (p i)) y j := ⟨oj.1,by rw [prev];exact oj.2⟩
  exact step.rev.noMiddle st j' (G.sym ed.2)

end
end Robust
