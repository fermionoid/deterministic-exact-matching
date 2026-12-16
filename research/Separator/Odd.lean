import Separator.Barrier

/-! Each component of a graph where every vertex is exposable has
exactly one exposed vertex in every maximum matching. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D : V → Prop}

theorem walkEnds {i j : V} (h : Walk G D i j) : D i ∧ D j := by
  induction h with
  | refl e => exact ⟨e,e⟩
  | step _ _ e ih => exact ⟨ih.1,e⟩

theorem concatenate {x y z : V} (a : Walk G D x y) (b : Walk G D y z) :
    Walk G D x z := by
  induction b with
  | refl _ => exact a
  | step _ e v ih => exact Walk.step ih e v

theorem reverseWalk {x y : V} (a : Walk G D x y) : Walk G D y x := by
  induction a with
  | refl e => exact Walk.refl e
  | step h e v ih =>
    exact concatenate (Walk.step (Walk.refl v) (G.sym e) (walkEnds h).2) ih

def comp (G : Graph V) (D : V → Prop) (x : V) := fun y => Walk G D x y

theorem connComp (G : Graph V) (D : V → Prop) (x : V) :
    Connected G (comp G D x) := by
  intro i j hi hj
  have h (v : V) (e : Walk G D x v) : Walk G (comp G D x) x v := by
    induction e with
    | refl hx => exact Walk.refl (Walk.refl hx)
    | step old edge hit ih => exact Walk.step ih edge (Walk.step old edge hit)
  exact concatenate (reverseWalk (h i hi)) (h j hj)

theorem compStable {p : V → V} (h : Resident G D p) (x : V) :
    Stable (comp G D x) p := by
  have fw (v : V) (hit : Walk G D x v) : Walk G D x (p v) := by
    rcases h.1.2 v with e|e
    · rwa [e]
    · exact Walk.step hit e ((residentStable h v).mpr (walkEnds hit).2)
  intro v
  exact ⟨fun a => by simpa only [comp,h.1.1 v] using fw (p v) a,fw v⟩

theorem forbidEdge {x y : V} (e : G.edge x y) {p : V → V}
    (pm : Best G D p) (dx : D x) (dy : D y) (px : p x=x) (py : p y=y) : x=y := by
  by_cases eq : x=y
  · exact eq
  let q := join p x y
  have legal := joinLegal pm.1.1 eq px py e
  have lt : holes G q D < holes G p D := by
    apply shrinkSize (i:=x)
    · intro i hi
      have : part q D i = i := hi.2
      have := hi.1
      unfold part q join at *
      grind
    · exact ⟨dx,by simp [part,px]⟩
    · intro h
      have hx := h.2
      unfold part q join at hx
      grind
  exact False.elim (Nat.not_lt_of_ge (pm.2 _ legal) lt)

/-- Move a desired hole into a maximum matching while losing only one
other hole, necessarily from the same component. -/
theorem transfer {x : V} (dx : D x) (exp : Exposable G D x)
    {p : V → V} (pm : Best G D p) (px : p x ≠ x) :
    ∃ y u, y ≠ x ∧ Walk G D x y ∧ p y = y ∧ Best G D u ∧
      u x = x ∧ (∀ j, p j = j → j ≠ y → u j=j) := by
  obtain ⟨q,qm,qx⟩ := exp
  have cp := compStable pm.1 x
  have cq := compStable qm.1 x
  obtain ⟨y,v,u,_,xy,hit,ends,uniq,hv,hu,_,_,_,fv,fu,_⟩ :=
    move qm.1.1 pm.1.1 p x qx px (fun j => ¬comp G D x j)
      (fun g => g (Walk.refl dx)) (fun j => not_congr (cq j)) (fun j => not_congr (cp j))
  have dest : Walk G D x y := Classical.byContradiction hit
  have dy := (walkEnds dest).2
  have rv : Resident G D v := by
    refine ⟨hv,?_⟩
    intro i hi
    have := qm.1.2 i hi
    have := pm.1.2 i hi
    specialize fv i
    grind
  have ru : Resident G D u := by
    refine ⟨hu,?_⟩
    intro i hi
    have := qm.1.2 i hi
    have := pm.1.2 i hi
    specialize fu i
    grind
  have py : p y = y := by
    by_cases h : p y=y
    · exact h
    have strict : holes G v D < holes G q D := by
      rw [residentCount rv, residentCount qm.1]
      apply shrinkSize (i:=x)
      · rintro i ⟨hi,fix⟩
        specialize fv i
        grind
      · exact ⟨dx,qx⟩
      · specialize fv x; grind
    exact False.elim (Nat.not_lt_of_ge (qm.2 _ hv) strict)
  have equ : holes G u D = holes G p D := by
    rw [residentCount ru, residentCount pm.1]
    let C := fun i => D i ∧ p i=i ∧ i≠y
    have h1 : size G (fun i => D i ∧ u i=i) = size G C + 1 := by
      rw [←singleton G x]
      apply addSize
      · intro i
        specialize fu i
        unfold C
        grind
      · unfold C; grind
    have h2 : size G (fun i => D i ∧ p i=i) = size G C + 1 := by
      rw [←singleton G y]
      apply addSize
      · unfold C; grind
      · unfold C; grind
    exact h1.trans h2.symm
  refine ⟨y,u,Ne.symm xy,dest,py,⟨ru,?_⟩,?_,?_⟩
  · intro f hf
    rw [equ]; exact pm.2 _ hf
  · specialize fu x; grind
  · intro j hj ne
    specialize fu j
    grind


theorem uniqueInComponent (loose : Loose G D) {x z : V} (path : Walk G D x z) :
    ∀ p, Best G D p → p x=x → p z=z → x=z := by
  induction path with
  | refl _ => exact fun _ _ _ _ => rfl
  | @step y z prev e dz ih =>
    intro p pm px pz
    have dy := (walkEnds prev).2
    by_cases py : p y=y
    · exact (ih p pm px py).trans (forbidEdge e pm dy dz py pz)
    by_cases eq : x=z
    · exact eq
    obtain ⟨k,q,_,_,_,qm,qy,keep⟩ := transfer dy (loose y dy) pm py
    by_cases a : x=k
    · have qz := keep z pz (by grind)
      have yz := forbidEdge e qm dy dz qy qz
      grind
    · have qx := keep x px a
      have xy := ih q qm qx qy
      grind

theorem meetHole (loose : Loose G D) {p : V → V} (pm : Best G D p)
    {x : V} (dx : D x) : ∃ z, Walk G D x z ∧ p z = z := by
  by_cases px : p x=x
  · exact ⟨x, Walk.refl dx,px⟩
  obtain ⟨z,_,_,walk,fix,_⟩ := transfer dx (loose x dx) pm px
  exact ⟨z,walk,fix⟩

/-- Each exposed vertex labels a whole component. -/
theorem oddComponent (loose : Loose G D) {z : V} (dz : D z) :
    OddNat (size G (comp G D z)) ∧
    (∀ u, comp G D z u → Feasible G (fun i => comp G D z i ∧ i≠u)) := by
  have remove (u : V) (cu : comp G D z u) : Feasible G (fun i => comp G D z i ∧ i≠u) := by
    obtain ⟨p,pm,fix⟩ := loose _ (walkEnds cu).2
    refine ⟨p,pm.1.1,?_⟩
    intro i h
    have nfp : p i ≠ i := fun g => h.2
      (uniqueInComponent loose (concatenate (reverseWalk h.1) cu) p pm g fix)
    have hit := (compStable pm.1 z i).mpr h.1
    have back := pm.1.1.1 i
    exact ⟨nfp,hit,by grind⟩
  refine ⟨?_,remove⟩
  have atz : comp G D z z := Walk.refl dz
  obtain ⟨p,hp,fit⟩ := remove z atz
  obtain ⟨k,hk⟩ := pairedEven G p hp.1 _ fit
  have sizeeq : size G (comp G D z) = size G (fun i => comp G D z i ∧ i≠z) + 1 := by
    rw [←singleton G z]
    apply addSize
    · grind
    · grind
  exact ⟨k,by rw [sizeeq,hk]⟩

end
end Separator
