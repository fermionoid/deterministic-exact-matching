import Recovery.Domain

/-! Independent components may be processed in any order. On all unsolved
components together, a first feasible edge and a signed minimum remain correct. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

def Prefer (G : Graph V) (o : Order V) (D : V → Prop) (p : V → V) (i : V) :=
  ∀ f, OnSet G D f → o.priority i (p i) ≤ o.priority i (f i)

def Cheapest (G : Graph V) (D : V → Prop) (s : Color V) (p : V → V) :=
  ∀ f, OnSet G D f → value G D s p ≤ value G D s f

def Selects (G : Graph V) (o : Order V) (D : V → Prop) (j : Nat)
    (s : Color V) (b : V → V) :=
  (∀ i, Leads o D j i → Prefer G o D b i) ∧ (LateSet o D j → Cheapest G D s b)

theorem Decisive.localRule (d : Decisive G o b s j D) (hb : PM G b) (sd : Stable D b) :
    Selects G o D j s b := by
  constructor
  · intro i lead f hf
    obtain ⟨pm,out⟩ := splice hb sd hf
    have h := d.1 i lead _ pm out
    rwa [pick_yes lead.1] at h
  · intro late f hf
    obtain ⟨pm,out⟩ := splice hb sd hf
    have h := d.2 late _ pm out
    have := priceSwap G D b f s
    omega

theorem Selects.join (part : Divide D A B) (sep : Separate G D A)
    (left : Selects G o A j s b) (right : Selects G o B j s b) : Selects G o D j s b := by
  have cut (f : V → V) (hf : OnSet G D f) : OnSet G A f ∧ OnSet G B f := by
    have sa := sep f hf
    exact ⟨hf.restrict part.left sa,hf.restrict part.right
      (by rw [←part.complement];exact restStable hf.stable sa)⟩
  constructor
  · intro i lead f hf
    obtain ⟨la,rb⟩ := cut f hf
    rcases (part.eqv i).mp lead.1 with ai|bi
    · exact left.1 i ⟨ai,lead.2.1,fun v h=>lead.2.2 v (part.left v h)⟩ f la
    · exact right.1 i ⟨bi,lead.2.1,fun v h=>lead.2.2 v (part.right v h)⟩ f rb
  · intro past f hf
    obtain ⟨la,rb⟩ := cut f hf
    rw [part.valueEq,part.valueEq G s f]
    exact Nat.add_le_add (left.2 (fun i h=>past i (part.left i h)) _ la)
      (right.2 (fun i h=>past i (part.right i h)) _ rb)

theorem selectsOnHard (hb : PM G b) (D : V → Prop) (sd : Stable D b)
    (plan : Plan G o b s a j D) (hard : Hard G D a) :
    Selects G o D j s b := by
  by_cases non : ∃ i, D i
  case neg =>
    refine ⟨fun i h=>False.elim (non ⟨i,h.1⟩),?_⟩
    intro late f hf
    exact Nat.le_of_eq (valueEq G D s (fun i h=>False.elim (non ⟨i,h⟩)))
  by_cases any : Single G D
  · have sub : Inside D D := fun _ h=>h
    have no := hard D sub (fun _ p=>p.stable) any non
    exact (plan D sub sd (any.atomic hb sd) no).localRule hb sd
  obtain ⟨A,sub,sep,⟨i,ai⟩,⟨v,dv,nv⟩⟩ := decompose any
  have part := divideRest sub
  have next : Separate G D (rest D A) := fun _ h=>restStable h.stable (sep _ h)
  have sa := sep b (onRestriction hb sd)
  have smallerL : size G A < size G D := shrinkSize sub dv nv
  have smallerR : size G (rest D A) < size G D := shrinkSize part.right (sub i ai)
    (fun e=>e.2 ai)
  exact Selects.join part sep
    (selectsOnHard hb A sa (plan.restrict sub) (hard.child sub sep))
    (selectsOnHard hb (rest D A) (restStable sd sa) (plan.restrict part.right)
      (hard.child part.right next))
termination_by size G D

def Strict (o : Order V) :=
  ∀ i v w, o.priority i v = o.priority i w → v=w

theorem choiceUnique {i : V} (strict : Strict o) (hb : OnSet G D b) (hf : OnSet G D f)
    (one : Prefer G o D b i) (two : Prefer G o D f i) : f i=b i :=
  strict _ _ _ (Nat.le_antisymm (two b hb) (one f hf))

theorem oppositeValue (hf : OnSet G D f) (c : Color V) :
    value G D (opposite c) f + value G D c f = size G D := by
  have all : selected G D (fun _=>1)=size G D := by rw [selectedConst,Nat.mul_one]
  unfold value bill
  rw [←selectedAdd]
  refine Eq.trans (selectedEq G ?_) all
  intro i di
  have n := Ne.symm (hf.2 i di).1
  have := c.unit i (f i)
  simp [opposite,n]; omega

theorem minimumValue (sig : Signed c s) (hb : OnSet G D b) (hf : OnSet G D f)
    (one : Cheapest G D s b) (two : Cheapest G D s f) : value G D c f=value G D c b := by
  have eq := Nat.le_antisymm (two _ hb) (one _ hf)
  rcases sig.sign with z|z
  · rwa [←z]
  rw [z] at eq
  have := oppositeValue hb c
  have := oppositeValue hf c
  omega

end
end Recovery
