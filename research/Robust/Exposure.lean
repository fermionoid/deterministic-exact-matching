import Robust.Repair

/-! Expose two prescribed vertices at low cost, with the option of
leaving one other reference pair untouched. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

structure Opened (G : Graph V) (D : V → Prop) (b p : V → V)
    (x y : V) : Prop where
  legal : Legal G p
  ends : Pair p x y
  outside : Outside b p D
  first : D x
  second : D y

theorem Opened.left (e : Opened G D b p x y) : p x=x := (e.ends.2 x).mpr (.inl rfl)
theorem Opened.right (e : Opened G D b p x y) : p y=y := (e.ends.2 y).mpr (.inr rfl)

theorem Opened.stays (e : Opened G D b p x y) (sd : Stable D b) : Stable D p := by
  have inv := e.legal.1
  have eq := e.outside
  unfold CliqueCompletion.Inv at inv
  unfold Outside at eq
  have other (i : V) (hi : ¬D i) : ¬D (p i) := by rw [eq i hi, sd]; exact hi
  intro i; grind

theorem Opened.into (e : Opened G D b p x y) (sd : Stable D b) :
    Two G D p x y :=
  ⟨e.legal,e.stays sd,e.first,e.second,e.ends.1,fun i _=>e.ends.2 i⟩

theorem openBase (hb : PM G b) (sd : Stable D b) (dx : D x) :
    Opened G D b (cut b x) x (b x) := by
  have bx := (sd x).mpr dx
  refine ⟨cutLegal hb.1 x,⟨Ne.symm (hb.2 x),?_⟩,?_,dx,bx⟩
  · intro i; have := hb.2 i; unfold cut; grind
  · intro i hi; unfold cut; grind

theorem frontHoles (hb : PM G b) (sd : Stable D b) (dx : D x) (dy : D y)
    (st : Stable S b) (nx : ¬S x) (ny : ¬S y) (ne : x≠y) (sep : b x≠y) :
    let E := fun i=>D i ∧ ¬S i ∧ i≠x ∧ i≠y
    Two G E (part b E) (b x) (b y) := by
  intro E
  have inv := hb.1.1
  unfold CliqueCompletion.Inv at inv
  refine ⟨partLegal hb.1 _,partStable _ _,?_,?_,by grind,?_⟩
  · have := (sd x).mpr dx
    have := st x
    have := hb.2 x
    unfold E; grind
  · have := (sd y).mpr dy
    have := st y
    have := hb.2 y
    unfold E; grind
  · intro i e
    have := sd i
    have := st i
    have := hb.2 i
    unfold part E at *
    grind

variable [DecidableEq V]

theorem cheapExpose (hb : PM G b) (sd : Stable D b) (fast : Fast G D o R (4*R+4))
    (dx : D x) (dy : D y) (ok : o.ok x y)
    (st : Stable S b) (small : size G S ≤ 2)
    (nx : ¬S x) (ny : ¬S y) (ne : x≠y) :
    ∃ p, Opened G D b p x y ∧ cost G b p ≤ 2*R ∧ Agrees b p S := by
  by_cases sep : b x=y
  · subst y
    refine ⟨_,openBase hb sd dx,by rw [cutFree];omega,?_⟩
    intro i hi;unfold cut;grind
  let E := fun i=>D i ∧ ¬S i ∧ i≠x ∧ i≠y
  let H := fun i=> i=x ∨ i=y
  have holes := frontHoles hb sd dx dy st nx ny ne sep
  have loss : size G D ≤ size G E+(4*R+4) := by
    have cnt : size G D ≤ size G E + size G (eitherPart S H) := by
      apply unionBound
      unfold eitherPart H E; grind
    have e : size G (eitherPart S H) ≤ size G S+size G H := unionBound (fun _ h=>h)
    have z : size G H=2 := countTwo ne
    omega
  obtain ⟨g,hg,short⟩ := fast E (fun _ h=>h.1) loss _ _ _ holes
    (o.pair _ _ _ _ ok (fullEdge hb x) (fullEdge hb y))
  let A := fun i=>D i ∧ ¬S i
  let p := pick A b (part g E)
  have sA := restStable sd st
  have sa : Stable A (part g E) := by
    intro i; unfold A part E; grind
  have legal : Legal G p := (pick_ok hb.1 (partLegal hg.1 E) sA sa).1
  have inside (i : V) (ei : E i) : p i=g i := by
    unfold p
    rw [pick_yes (s:=A) (show A i from ⟨ei.1,ei.2.1⟩)]
    simp [part,ei,(hg.2 i ei).2]
  have out (i : V) (na : ¬A i) : p i=b i := pick_no na _ _
  have hole (i : V) (hi : H i) : p i=i := by
    have ai : A i := by unfold H at hi;unfold A;grind
    rw [show p i=part g E i from pick_yes ai b _,part_outside]
    unfold H at hi;unfold E;grind
  refine ⟨p,⟨legal,⟨ne,?_⟩,fun _ h=>out _ (fun a=>h a.1),dx,dy⟩,?_,
     fun _ h=>out _ (fun a=>a.2 h)⟩
  · intro i
    by_cases h : H i
    · exact iff_of_true (hole i h) h
    · refine iff_of_false ?_ h
      by_cases ai : A i
      · have ei : E i := by unfold E;unfold H at h;exact ⟨ai.1,ai.2,by grind⟩
        rw [inside i ei];exact (hg.2 i ei).1
      · rw [out i ai];exact hb.2 _
  · apply Nat.le_trans _ short
    change total G.vs (charge b p) ≤ _
    apply lessTotal
    intro i _
    by_cases ei : E i
    · have := (hg.2 i ei).1
      unfold charge part one
      rw [inside i ei]
      grind
    by_cases hi : H i
    · simp [charge,hole _ hi]
    have ai : ¬A i := by unfold E at ei;unfold H at hi;unfold A;grind
    simp [charge,out _ ai]

end
end Robust
