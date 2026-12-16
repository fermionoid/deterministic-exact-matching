import Robust.Short

/-! Counting missing neighbors. A degree-sum inequality on each eligible
pair implies a repair with at most two new edges. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def miss (G : Graph V) (A : V → Prop) (x : V) := size G (fun j=>A j ∧ ¬adj G x j)

theorem missMono (sub : Inside A D) (G : Graph V) (x : V) : miss G A x ≤ miss G D x :=
  subSize (fun i h=>⟨sub i h.1,h.2⟩)

theorem missCount (G : Graph V) (A : V → Prop) (x : V) :
    size G A=size G (fun j=>A j ∧ adj G x j)+miss G A x :=
  splitSize G A (adj G x)

theorem missBase (G : Graph V) (x : V) : deg G x+miss G whole x = G.vs.length := by
  have e : (fun j=>whole j ∧ ¬adj G x j) = fun j=>¬adj G x j := by
    funext i; apply propext; simp [whole]
  rw [miss,e];exact complSize G _

theorem wholeCount (G : Graph V) : size G whole=G.vs.length := by simp [size,mass,whole]

theorem interCount (G : Graph V) (A B : V → Prop) :
    size G A+size G B = size G (eitherPart A B)+size G (fun i=>A i ∧ B i) := by
  unfold size mass
  rw [←addTotal,←addTotal]
  apply changeTotal
  intro i _
  unfold eitherPart one;grind

theorem introBound (G : Graph V) (A B : V → Prop)
    (sub : Inside B A) (D : V → Prop) :
    size G B ≤ size G (fun i=>A i ∧ D i) + size G (fun i=>B i ∧ ¬D i) := by
  apply unionBound
  intro i hi
  by_cases d : D i
  · exact .inl ⟨sub i hi,d⟩
  exact .inr ⟨hi,d⟩

theorem internalDegree (G : Graph V) (A : V → Prop) (x : V) (n : Nat)
    (le : deg G x ≤ n) : size G A ≤ n+miss G A x := by
  have ext : size G (fun i=>A i ∧ adj G x i) ≤ deg G x := subSize (fun _ h=>h.2)
  have := missCount G A x;omega

theorem Two.outerSize (a : Two G D p x y) :
    size G (outer G D p x)+miss G D x = size G D := by
  have eq : size G (outer G D p x) = size G (fun i=>D i ∧ adj G x i) := by
    rw [←invSize G a.legal.1 (fun i=>D i ∧ adj G x i)]
    exact sameSize (fun i=>and_congr (a.stable i).symm Iff.rfl)
  rw [eq];exact (missCount G D x).symm

theorem Two.boundary (a : Two G D p x y) (limit : G.vs.length ≤ size G D+k) :
    deg G x ≤ size G (outer G D p x)+k := by
  have := a.outerSize
  have := missBase G x
  have := missMono (D:=whole) (A:=D) (fun _ _=>trivial) G x
  omega

theorem Two.emptyOuter (a : Two G D p x y) (none : ¬∃ i,outer G D p x i)
    (i : V) (di : D i) : ¬adj G x i := by
  intro h
  exact none ⟨p i,(a.stable i).mpr di,by rw [a.legal.1];exact h⟩

theorem Two.oneStepBound (a : Two G D p x y) (bad : Stuck G D p 2) :
    size G D ≤ miss G D x + miss G D y := by
  have z : size G (outer G D p x) ≤ miss G D y := by
    apply subSize
    intro i oi
    exact ⟨oi.1,fun h=>a.noMiddle bad oi (G.sym h.2)⟩
  have := a.outerSize;omega

theorem fastDense (enough : ∀ x y, D x → D y → x≠y → ¬G.edge x y →
      miss G D x+miss G D y+212 < size G D) :
    Fast G D (unrestricted G) 2 212 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨E,p,x,y,sub,lim,ext,_,st⟩ := notFast no
  have := enough x y (sub x ext.first) (sub y ext.second) ext.distinct (ext.close st (by decide))
  have := ext.oneStepBound st
  have := missMono sub G x
  have := missMono sub G y
  omega

/-- Sufficient for two-edge repairs on a balanced bipartite piece. -/
theorem fastCross (part : Divide D A B)
    (mode : ∀ i j, D i → D j → (o.ok i j ↔ ((A i ∧ B j) ∨ (A j ∧ B i))))
    (enough : ∀ i j,A i → B j → miss G B i + miss G A j +212 < size G B) :
    Fast G D o 2 212 := by
  have fail {E : V → Prop} {p : V → V} {x y : V} (sub : Inside E D)
      (lim : size G D ≤ size G E + 212) (u : Two G E p x y)
      (bad : Stuck G E p 2) (ax : A x) (by' : B y) : False := by
    let H := fun i=> E i ∧ B i ∧ adj G x i
    have exclude := u.close bad (by decide)
    have dis (i : V) (hi : H i) : p i≠i := by
      have := hi.2.2.1
      have := hi.2.2.2
      have := u.holes i hi.1
      grind
    have cnt : size G H ≤ miss G A y := by
      apply imageSize u.legal.1
      intro i hi
      have j := (u.stable i).mpr hi.1
      have matchI := (u.legal.2 i).resolve_left (dis i hi)
      have across' := (mode i (p i) (sub i hi.1) (sub _ j)).mp (o.edge i _ matchI)
      have bI := hi.2.1
      have ai := (across'.resolve_left (fun e=>part.sep _ e.1 bI)).1
      have out : outer G E p x (p i) := ⟨j,by rw [u.legal.1];exact hi.2.2⟩
      exact ⟨ai,fun h=>u.noMiddle bad out (G.sym h.2)⟩
    have skipped : size G B ≤ size G H + miss G B x + size G (rest D E) := by
      let P := fun i=>B i ∧ adj G x i
      have bound : size G P ≤ size G H+size G (rest D E) := by
        apply unionBound
        intro i pi
        by_cases e : E i
        · exact .inl ⟨e,pi⟩
        · exact .inr ⟨part.right i pi.1,e⟩
      have m : size G B = size G P+miss G B x := missCount G B x
      omega
    have := enough x y ax by'
    have := remainingCost (G:=G) sub
    omega
  apply Classical.byContradiction
  intro no
  obtain ⟨E,p,x,y,sub,lim,u,ok,bad⟩ := notFast no
  rcases (mode x y (sub _ u.first) (sub _ u.second)).mp ok with xs|ys
  · exact fail sub lim u bad xs.1 xs.2
  · exact fail sub lim u.rev bad ys.1 ys.2

end
end Robust
