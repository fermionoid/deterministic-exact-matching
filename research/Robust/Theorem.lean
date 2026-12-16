import Robust.Intermediate

/-! Exact search for graphs with a bounded degree-sum defect, using
local interpolation and all vertex subsets up to the stated bound.
Research draft · Awaiting independent review. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V} {X Y : V → Prop} {m : Nat}

def Between (G : Graph V) (D : V → Prop) (c : Color V) (t : Int) :=
  ∃ f g, OnSet G D f ∧ OnSet G D g ∧ amount G D c f ≤ t ∧ t ≤ amount G D c g

def Response (G : Graph V) (D : V → Prop) (c : Color V) (t y : Int) :=
  (t=y ∧ Attains G D c y) ∨
  ∃ p x z q, Two G D p x z ∧ Permitted G D p ∧ amount G D c p=t ∧
    Nearest G D p q ∧ amount G D c q=y

theorem responds {t : Int} (request : Between G D c t) :
    ∃ y, Response G D c t y := by
  obtain ⟨f,g,hf,hg,lo,hi⟩ := request
  obtain ⟨p,eq,use,full|⟨x,z,near⟩⟩ := intermediate hf hg lo hi
  · exact ⟨_,.inl ⟨rfl,p,full,eq⟩⟩
  obtain ⟨w,⟨q,hq,price⟩,small⟩ :=
    leastNat (fun w=>∃ q, OnSet G D q ∧ localChanges G D p q=w)
      (n:=localChanges G D p f) ⟨f,hf,rfl⟩
  exact ⟨_,.inr ⟨p,x,z,q,near,use,eq,⟨hq,fun u hu=>by
    rw [price]; exact small _ ⟨u,hu,rfl⟩⟩,rfl⟩⟩

theorem chooseTour (G : Graph V) (D : V → Prop) (c : Color V) :
    ∃ Q, Tour G D c Q := by
  let call := fun (t : Int) (m : Between G D c t)=>(responds m).choose
  let label := fun y=>∃ t, ∃ m : Between G D c t, call t m=y
  let endpt := fun y=>∃ p s, OnSet G D p ∧ Signed c s ∧
      (∀ q, OnSet G D q → amount G D s p ≤ amount G D s q) ∧ amount G D c p=y
  let Q := fun y=>label y ∨ endpt y
  refine ⟨Q,?_,?_,?_⟩
  · rintro y (⟨t,m,rfl⟩|⟨p,_,hp,_,_,rfl⟩)
    · have h : Response G D c t (call t m) := (responds m).choose_spec
      rcases h with h|⟨_,_,_,q,_,_,_,n,w⟩
      · exact h.2
      · exact ⟨q,n.1,w⟩
    · exact ⟨p,hp,rfl⟩
  · exact fun p s hp sig lo=>.inr ⟨p,s,hp,sig,lo,rfl⟩
  · intro p q hp hq t lo hi
    have m : Between G D c t := ⟨p,q,hp,hq,lo,hi⟩
    have h : Response G D c t (call t m) := (responds m).choose_spec
    have y : Q (call t m) := .inl ⟨t,m,rfl⟩
    rcases h with ⟨eq,_⟩|⟨p,x,z,q,two,allowed,val,near,eq⟩
    · exact .inl (by rwa [eq])
    · exact .inr ⟨p,x,z,q,two,allowed,val,near,by rwa [eq]⟩

theorem tablesExist (G : Graph V) (c : Color V) :
    ∃ L, OnAtoms G c L :=
  ⟨fun D=>(chooseTour G D c).choose,fun D _ _=>(chooseTour G D c).choose_spec⟩

/-- Ambient order n. The input h bounds n-deg(x)-deg(y) at every
missing pair of distinct vertices. Each local table reports the extrema
and a full or nearest two-hole response at each intervening integer. -/
theorem degreeSum (ore : Ore G h) (tables : OnAtoms G c L) (v : Int) :
    Search G c (combineAtoms G c L) (160*(h+1280)) v ↔
      ∃ p, PM G p ∧ weight G c p=v :=
  oreSearch (samplesOnAtoms tables) ore v

/-- With m vertices per shore and degree-sum defect h measured only
across the two shores, the same assertion holds. -/
theorem balancedDegreeSum (t : Balanced G X Y m h) (tables : OnAtoms G c L) (v : Int) :
    Search G c (combineAtoms G c L) (160*(h+1280)) v ↔
      ∃ p, PM G p ∧ weight G c p=v :=
  bipartiteSearch (samplesOnAtoms tables) t v

/-- Half-degree form. The integral inequality allows odd order as well. -/
theorem minimumDegree (high : ∀ i,G.vs.length ≤ 2*(deg G i+h))
    (tables : OnAtoms G c L) (v : Int) :
    Search G c (combineAtoms G c L) (160*(2*h+1280)) v ↔
      ∃ p, PM G p ∧ weight G c p=v :=
  degreeSum (by intro i j _ _;have := high i;have := high j;omega) tables v

theorem fastGraph (quick : Fast G whole o R (tolerance R))
    (tables : OnAtoms G c L) (v : Int) :
    Search G c (combineAtoms G c L) (budget R) v ↔
      ∃ p, PM G p ∧ weight G c p=v :=
  fastSearch (samplesOnAtoms tables) quick v

end
end Robust

#print axioms Robust.intermediate
#print axioms Robust.samplesOnAtoms
#print axioms Robust.tablesExist
#print axioms Robust.degreeSum
#print axioms Robust.balancedDegreeSum
#print axioms Robust.minimumDegree
#print axioms Robust.fastGraph
