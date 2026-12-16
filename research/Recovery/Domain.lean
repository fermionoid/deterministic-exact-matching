import Recovery.Description

/-! Local choices use only the active graph. No reference matching occurs
in OnSet, Separate, Single or Hard. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

def OnSet (G : Graph V) (D : V → Prop) (p : V → V) :=
  Legal G p ∧ Fits p D

def Separate (G : Graph V) (D A : V → Prop) :=
  ∀ p, OnSet G D p → Stable A p

def Single (G : Graph V) (D : V → Prop) :=
  ∀ H, Separate G D H → ∀ x, D x → H x → Inside D H

def Hard (G : Graph V) (D : V → Prop) (a : Nat) :=
  ∀ A, Inside A D → Separate G D A → Single G A → (∃ i, A i) → ¬Easy G A a

def value (G : Graph V) (D : V → Prop) (c : Color V) (b : V → V) :=
  bill G D b c.w

theorem onWhole (G : Graph V) (c : Color V) (b : V → V) :
    value G whole c b = score G c b := selAll G whole _ (by simp [whole])

theorem Divide.valueEq (part : Divide D A B) (G : Graph V) (c : Color V) (b : V → V) :
    value G D c b = value G A c b+value G B c b := part.sum G _

theorem valueEq (G : Graph V) (D : V → Prop) (c : Color V)
    (h : ∀ i, D i → f i=b i) : value G D c f=value G D c b :=
  selectedEq G (by intro i di; rw [h i di])

theorem onRestriction (hb : PM G b) (sd : Stable D b) :
    OnSet G D b := ⟨hb.1,fun i di=>⟨hb.2 i,(sd i).mpr di⟩⟩

theorem OnSet.stable (hf : OnSet G D f) : Stable D f := stable_of_fits hf.1.1 hf.2

theorem OnSet.restrict (hf : OnSet G D f) (sub : Inside A D) (sa : Stable A f) :
    OnSet G A f := ⟨hf.1,fun i hi=>⟨(hf.2 i (sub i hi)).1,(sa i).mpr hi⟩⟩

theorem OnSet.glue (part : Divide D A B) (ha : OnSet G A f) (hb : OnSet G B b) :
    ∃ p, OnSet G D p ∧ (∀ i, A i → p i=f i) ∧ (∀ i, B i → p i=b i) := by
  let q := Separator.part b B
  have st : Stable A q := by
    intro i
    by_cases bi : B i
    · have nb := part.rev.sep i bi
      have h := (hb.2 i bi).2
      have := part.rev.sep _ h
      simp [q,Separator.part,bi,h,nb,this]
    · unfold q; rw [part_outside b B i bi]
  let p := pick A q f
  have la (i : V) (ai : A i) : p i=f i := pick_yes ai _ _
  have rb (i : V) (bi : B i) : p i=b i := by
    unfold p
    rw [pick_no (part.rev.sep i bi)]
    simp [q,Separator.part,bi,(hb.2 i bi).2]
  refine ⟨p,⟨(pick_ok (partLegal hb.1 B) ha.1 st ha.stable).1,?_⟩,la,rb⟩
  intro i di
  rcases (part.eqv i).mp di with ai|bi
  · rw [la _ ai]; exact ⟨(ha.2 i ai).1,part.left _ (ha.2 i ai).2⟩
  · rw [rb _ bi]; exact ⟨(hb.2 i bi).1,part.right _ (hb.2 i bi).2⟩

theorem splice (hb : PM G b) (sd : Stable D b) (hf : OnSet G D f) :
    PM G (pick D b f) ∧ Outside b (pick D b f) D := by
  refine ⟨⟨(pick_ok hb.1 hf.1 sd hf.stable).1,?_⟩,fun _ nd=>pick_no nd b f⟩
  intro i
  by_cases di : D i
  · rw [pick_yes di]; exact (hf.2 i di).1
  · rw [pick_no di]; exact hb.2 _


theorem stableOn {p q : V → V} (hp : Inv p) (sub : Inside A D) (st : Stable A q)
    (same : ∀ i, D i → p i=q i) : Stable A p := by
  have h (i : V) (ai : A i) : A (p i) := by
    rw [same i (sub i ai)]
    exact (st i).mpr ai
  exact fun i=>⟨fun a=>by simpa only [hp i] using h (p i) a,h i⟩

theorem Single.atomic (single : Single G D) (hb : PM G b) (sd : Stable D b) :
    Atom G b D := by
  intro H fr v dv hv
  let T := fun i=>D i ∧ H i
  have sep : Separate G D T := by
    intro p hp
    obtain ⟨hg,go⟩ := splice hb sd hp
    have closed : Stable T (pick D b p) := fun i=>and_congr
      (preserves hg sd go i) (fr _ hg go i)
    exact stableOn hp.1.1 (fun _ h=>h.1) closed
      (fun _ d=>(pick_yes d _ _).symm)
  exact fun i hi=>(single T sep v dv ⟨dv,hv⟩ i hi).2

theorem Separate.child (sep : Separate G D A) (sub : Inside A D)
    (part : Separate G A B) : Separate G D B :=
  fun f hf=>part f (hf.restrict sub (sep f hf))

theorem Hard.child (hard : Hard G D a) (sub : Inside A D)
    (sep : Separate G D A) : Hard G A a :=
  fun _ u part=>hard _ (u.thenIn sub) (sep.child sub part)

theorem decompose (h : ¬Single G D) :
    ∃ A, Inside A D ∧ Separate G D A ∧ (∃ i, A i) ∧ (∃ i, rest D A i) := by
  apply Classical.byContradiction
  intro none
  apply h
  intro H sep v dv hv i di
  apply Classical.byContradiction
  intro hi
  let A := fun j=>D j ∧ H j
  exact none ⟨A,fun _ a=>a.1,fun p hp j=>and_congr (hp.stable j) (sep p hp j),
      ⟨v,dv,hv⟩,⟨i,di,fun e=>hi e.2⟩⟩

theorem priceSwap (G : Graph V) (D : V → Prop) (b f : V → V) (s : Color V) :
    score G s (pick D b f) + value G D s b = score G s b + value G D s f := by
  have split := divideRest (show Inside D whole from fun _ _=>trivial)
  have same : value G D s (pick D b f) = value G D s f :=
    valueEq G D s (fun _ d=>pick_yes d _ _)
  have other : value G (rest whole D) s (pick D b f) = value G (rest whole D) s b :=
    valueEq G _ _ (fun _ d=>pick_no d.2 _ _)
  rw [←onWhole,←onWhole G s b,split.valueEq,split.valueEq G s b,same,other]
  omega


end
end Recovery
