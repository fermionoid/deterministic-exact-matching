import Robust.Shores

/-! Handle large independent sets and almost complete pieces under the
Ore degree-sum bound. The constant k covers the deletion and degree losses. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V}

def Ore (G : Graph V) (h : Nat) :=
  ∀ x y, x≠y → ¬G.edge x y → G.vs.length ≤ deg G x+deg G y+h

def Anti (G : Graph V) (A B : V → Prop) :=
  ∀ i j,A i → B j → ¬adj G i j

theorem Anti.flip (anti : Anti G A B) : Anti G B A :=
  fun i j hi hj v=>anti j i hj hi (adjSym v)

theorem Anti.upper (anti : Anti G A B) (by' : B y) :
    deg G y+size G A ≤ G.vs.length := by
  have h : size G A ≤ miss G whole y := subSize (fun i e=>⟨trivial,anti.flip _ _ by' e⟩)
  have := missBase G y
  omega

theorem Anti.separate (anti : Anti G A B) (part : Divide D A B) :
    Separate G D A := by
  intro f hf
  have fw (i : V) (ai : A i) : A (f i) := by
    have di := part.left _ ai
    have dj := (hf.stable i).mpr di
    have ed : adj G i (f i) := ⟨Ne.symm (hf.2 i di).1,(hf.1.2 i).resolve_left (hf.2 i di).1⟩
    exact ((part.eqv _).mp dj).resolve_right (fun b=>anti i _ ai b ed)
  exact fun i=>⟨fun e=>by simpa only [hf.1.1 i] using fw (f i) e,fw i⟩

theorem nearby (ore : Ore G h) (ind : Independent G A)
    (big : G.vs.length ≤ 2*size G A+3*k) (gap : h≤k)
    (two : 1<size G A) :
    ∀ i, A i → miss G (remaining A) i ≤4*k := by
  obtain ⟨x,y,ax,ay,ne⟩ := pairGap G two
  intro i ai
  obtain ⟨j,aj,ij⟩ : ∃ j,A j ∧ i≠j := by
    by_cases e : i=x
    · exact ⟨y,ay,by grind⟩
    exact ⟨x,ax,e⟩
  have u := ore i j ij (fun e=>ind i j ai aj ⟨ij,e⟩)
  have v := Anti.upper (G:=G) (show Anti G A A from ind) aj
  have eq : size G A + miss G (remaining A) i ≤ miss G whole i := by
    let Y := fun j=>remaining A j ∧ ¬adj G i j
    have dis : ∀ j,A j → ¬Y j := fun _ a e=>e.1 a
    have sum := addSize (G:=G) (C:=eitherPart A Y) (fun _=>Iff.rfl) dis
    have pay : size G (eitherPart A Y) ≤ miss G whole i := by
      apply subSize
      intro v hit
      exact ⟨trivial,hit.elim (fun a=>ind _ _ ai a) (fun u=>u.2)⟩
    rw [sum] at pay;exact pay
  have := missBase G i;omega

theorem forcedPair (hb : PM G b) (ind : Independent G A) :
    let E := pairedSet A b
    size G A = size G (rest E A) := by
  intro E
  have out (i : V) (hi : A i) : ¬A (b i) :=
    fun a=>ind _ _ hi a ⟨Ne.symm (hb.2 i),fullEdge hb _⟩
  have eq : rest E A=(fun i=>A (b i)) := by
    funext i;apply propext
    have := out i
    unfold E rest pairedSet
    grind
  rw [eq,invSize G hb.1.1]

theorem largeIndependent (hb : PM G b) (test : Samples G c L)
    (ore : Ore G h) (ind : Independent G A)
    (big : G.vs.length ≤ 2*size G A+3*k) (gap : h≤k)
    (two : 1<size G A) (high : 1280≤k) :
    Hit G whole b c L (160*k) := by
  let E := pairedSet A b
  let W := remaining E
  have st := pairClosedSet hb A
  have sw : Stable W b := fun i=>not_congr (st i)
  have part : Divide E A (rest E A) := divideRest (fun _ a=>.inl a)
  have eq : size G A=size G (rest E A) := forcedPair hb ind
  have many (i : V) (ai : A i) : miss G (rest E A) i ≤ 4*k :=
    Nat.le_trans (missMono (D:=remaining A) (A:=rest E A) (fun _ a=>a.2) G i)
      (nearby ore ind big gap two i ai)
  have get := thickShore test hb (D:=E) st high part ind eq many
  have back : rest whole W=E := by
    funext i;apply propext
    unfold W remaining rest whole;grind
  have cnt : size G W ≤ 3*k := by
    have h1 := part.count G
    have h2 : size G E+size G W=G.vs.length := complSize G E
    omega
  rw [←back] at get
  exact (putAside hb (D:=whole) (by intro; rfl) (fun _ _=>trivial) sw get).weaken (by omega)

theorem nearClique (test : Samples G c L) (hb : PM G b) (sd : Stable D b)
    (big : 1280≤k) (close : ∀ i,D i → miss G D i ≤4*k) :
    Hit G D b c L (12*k) := by
  by_cases small : size G D≤12*k
  · exact (allAside test hb sd).weaken small
  have quick : Fast G D (unrestricted G) 2 212 := by
    apply fastDense
    intro i j di dj _ _
    have := close i di
    have := close j dj
    omega
  exact (test.direct hb sd (R:=2) quick).weaken (by rw [twoBudget.1];omega)

end
end Robust
