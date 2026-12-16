import Robust.Together

/-! Take one fixed local list per atom. The combined list factors over
all partitions respected by perfect matchings, including newly formed ones. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V} {u v : Int}

def Component (G : Graph V) (D A : V → Prop) :=
  Inside A D ∧ Separate G D A ∧ Single G A ∧ ∃ i,A i

def combineAtoms (G : Graph V) (c : Color V) (L : Table V) (D : V → Prop) (t : Int) :=
  ∃ p, OnSet G D p ∧ amount G D c p=t ∧
    ∀ A,Component G D A → L A (amount G A c p)

theorem childComponent (part : Divide D A B) (sep : Separate G D A)
    (u : Component G A U) : Component G D U :=
  ⟨u.1.thenIn part.left,sep.child part.left u.2.1,u.2.2⟩

theorem intoChild (part : Divide D A B) (sep : Separate G D A)
    (hp : OnSet G D p) (u : Component G D U) (left : Inside U A) :
    Component G A U := by
  refine ⟨left,?_,u.2.2⟩
  intro f hf
  obtain ⟨q,hq,qa,_⟩ := OnSet.glue part hf (sides part sep hp).2
  exact stableOn hf.1.1 left (u.2.1 _ hq) (fun _ a=>(qa _ a).symm)

theorem atomicSide (part : Divide D A B) (sep : Separate G D A)
    (hp : OnSet G D p) (u : Component G D U) :
    Inside U A ∨ Inside U B := by
  by_cases yes : ∃ i,U i ∧ A i
  case neg =>
    exact .inr fun i hi=> ((part.eqv _).mp (u.1 _ hi)).resolve_left
      (fun ai=>yes ⟨i,hi,ai⟩)
  obtain ⟨i,ui,ai⟩ := yes
  let S := fun v=>U v ∧ A v
  have localS : Separate G U S := by
    intro g hg
    have st := u.2.1 _ hp
    have tailOn := hp.restrict (remainIn D U) (restStable hp.stable st)
    obtain ⟨q,hq,qu,_⟩ := OnSet.glue (divideRest u.1) hg tailOn
    have cl : Stable S q := fun j=>and_congr (u.2.1 q hq j) (sep _ hq j)
    exact stableOn hg.1.1 (A:=S) (fun _ h=>h.1) cl (fun _ a=>(qu _ a).symm)
  have hit := u.2.2.1 S localS i ui ⟨ui,ai⟩
  exact .inl (fun i hi=>(hit i hi).2)

theorem jointProduct (part : Divide D A B) (sep : Separate G D A)
    (left : combineAtoms G c L A u) (right : combineAtoms G c L B v) :
    combineAtoms G c L D (u+v) := by
  obtain ⟨p,hp,e,fst⟩ := left
  obtain ⟨q,hq,k,snd⟩ := right
  obtain ⟨g,hg,ga,gb⟩ := OnSet.glue part hp hq
  refine ⟨g,hg,?_,?_⟩
  · rw [amountPart c hg (sep _ hg) part,amountAgree G c ga,amountAgree G c gb,e,k]
  intro U h
  rcases atomicSide part sep hg h with a|b
  · rw [amountAgree G c (p:=g) (q:=p) (D:=U) (fun _ x=>ga _ (a _ x))]
    exact fst U (intoChild part sep hg h a)
  · rw [amountAgree G c (p:=g) (q:=q) (D:=U) (fun _ x=>gb _ (b _ x))]
    exact snd U (intoChild part.rev (fullOther part sep) hg h b)

theorem joinEquation (part : Divide D A B) (sep : Separate G D A) (c : Color V)
    (L : Table V) :
    combineAtoms G c L D = sums (combineAtoms G c L A) (combineAtoms G c L B) := by
  funext t;apply propext
  constructor
  · rintro ⟨p,hp,eq,sel⟩
    obtain ⟨pa,pb⟩ := sides part sep hp
    refine ⟨_,_,⟨p,pa,rfl,fun U h=>sel _ (childComponent part sep h)⟩,
      ⟨p,pb,rfl,fun U h=>sel _ (childComponent part.rev (fullOther part sep) h)⟩,?_⟩
    rw [←amountPart c hp (sep _ hp) part,eq]
  · rintro ⟨u,v,left,right,rfl⟩
    exact jointProduct part sep left right

def OnAtoms (G : Graph V) (c : Color V) (L : Table V) :=
  ∀ D, Single G D → (∃ i,D i) → Tour G D c (L D)

theorem productTour (base : OnAtoms G c L) (D : V → Prop) :
    Tour G D c (combineAtoms G c L D) := by
  by_cases non : ∃ i,D i
  case neg =>
    have eq : D = fun _=>False := funext fun _=>propext (iff_of_false
      (fun h=>non ⟨_,h⟩) id)
    have zero (p : V → V) : amount G D c p=0 := by simp [amount,value,bill,eq,selected]
    have trivial (p : V → V) (hp : OnSet G D p) :
        combineAtoms G c L D (amount G D c p) := by
      refine ⟨p,hp,rfl,?_⟩
      rintro U ⟨inc,_,_,i,hi⟩
      exact False.elim (non ⟨i,inc i hi⟩)
    refine ⟨fun u h=>by obtain ⟨p,hp,eq,_⟩:=h;exact ⟨p,hp,eq⟩,fun p _ hp _ _=>trivial p hp,?_⟩
    intro p q hp hq t low high
    have := zero p;have := zero q
    rw [show t=amount G D c p by omega]
    exact .inl (trivial p hp)
  by_cases single : Single G D
  · have eq : combineAtoms G c L D=L D := by
      funext u;apply propext
      constructor
      · rintro ⟨p,hp,rfl,sel⟩
        exact sel D ⟨fun _ h=>h,fun _ h=>h.stable,single,non⟩
      · intro hu
        obtain ⟨p,hp,eq⟩ := (base D single non).sound u hu
        refine ⟨p,hp,eq,?_⟩
        rintro U ⟨inc,sep,_,i,ui⟩
        have back := single U sep i (inc _ ui) ui
        have same : U=D := funext fun i=>propext ⟨inc i,back i⟩
        rwa [same,eq]
    rw [eq]
    exact base _ single non
  obtain ⟨A,sub,sep,⟨i,ai⟩,⟨j,dj,nj⟩⟩ := decompose single
  have l : size G A<size G D := shrinkSize sub dj nj
  have r : size G (rest D A)<size G D := shrinkSize (remainIn D A) (sub _ ai) (fun e=>e.2 ai)
  rw [joinEquation (divideRest sub) sep]
  exact Tour.together (divideRest sub) sep (productTour base A) (productTour base (rest D A))
termination_by size G D

theorem samplesOnAtoms (base : OnAtoms G c L) : Samples G c (combineAtoms G c L) :=
  toursGiveSamples (productTour base) (fun _ _ _ split sep _ _=>jointProduct split sep)

end
end Robust
