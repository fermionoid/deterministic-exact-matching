import Recovery.Budget

/-! Short descriptions for each attainable score. The prefix and the sign
are global, all exceptional edges are specified at once. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

theorem describeDomain
    (hb : PM G b) (abig : 4 ≤ a) (lpos : 1 ≤ L) (level : G.vs.length ≤ 2^L)
    (goals : Objectives G o c b (threshold a L+1) (gainLimit a L) j s S)
    (D : V → Prop) (sd : Stable D b) (unused : ∀ i, S i → ¬D i)
    (l : Nat) (room : size G D ≤ 2^l) :
    Describe G o b s a j D (rate L l*size G D) := by
  by_cases small : size G D ≤ a
  · exact DescribedSmall small
  have recourse (A : V → Prop) (inc : Inside A D) (st : Stable A b)
      (lt : size G A < size G D) (h : Nat) (cap : size G A ≤ 2^h) :
      Describe G o b s a j A (rate L h*size G A) :=
    describeDomain hb abig lpos level goals A st
      (fun i e v=>unused i e (inc i v)) h cap
  by_cases cut : CanSplit G D a b
  · obtain ⟨_,_,_,_,_,split⟩ := cut
    cases l with
    | zero => simp at room; omega
    | succ h => exact splitBudget hb sd abig split room recourse
  rcases eitherLead D o j with ⟨v,lead⟩|late
  · have first : Favored G o b D v := fun f hf fo=>
      prefixChoice hb sd cut abig lpos level unused goals.order lead.1 lead.2.1 lead.2.2 hf fo
    let A := rest D (pairOf b v)
    have sub : Inside A D := fun _ e=>e.1
    have lt : size G A < size G D :=
      shrinkSize sub lead.1 (fun e=>e.2 (.inl rfl))
    have tailPlan := recourse A sub (restStable sd (pairStable hb v)) lt l (by omega)
    exact (describeFirst lead first tailPlan).weaken
      (Nat.mul_le_mul_left _ (Nat.le_of_lt lt))
  · have near := suffixChoice hb sd cut abig lpos level unused goals late
    exact (describeMin late hb sd near).weaken
      (Nat.mul_le_mul_right _ (by unfold rate; omega))
termination_by size G D

theorem chooseFirst (G : Graph V) (o : Order V) (D : V → Prop)
    (P : (V → V) → Prop) (any : ∃ f, P f) :
    ∃ b, P b ∧ ∀ f, P f → ∀ x, D x → ¬Improves o b f x := by
  obtain ⟨f0,h0⟩ := any
  by_cases e : ∃ v, D v
  case neg => exact ⟨f0,h0,fun _ _ x h=>False.elim (e ⟨x,h⟩)⟩
  obtain ⟨i,di⟩ := e
  obtain ⟨m,⟨v,dv,mv⟩,early⟩ := leastNat (fun m=>∃ v, D v ∧ o.row v=m)
    (n:=o.row i) ⟨i,di,rfl⟩
  obtain ⟨k,⟨g,pg,eq⟩,best⟩ :=
    leastNat (fun k=>∃ f, P f ∧ o.priority v (f v)=k)
      (n:=o.priority v (f0 v)) ⟨f0,h0,rfl⟩
  let A := exceptOne D v
  have lt : size G A < size G D :=
    shrinkSize (fun _ h=>h.1) dv (fun h=>h.2 rfl)
  obtain ⟨b,⟨pb,bv⟩,opt⟩ := chooseFirst G o A (fun f=>P f ∧ f v=g v) ⟨g,pg,rfl⟩
  refine ⟨b,pb,?_⟩
  intro f pf x dx better
  by_cases xv : x=v
  · subst x
    have h := best _ ⟨f,pf,rfl⟩
    have z := better.1
    rw [bv] at z
    omega
  have lv : o.row v < o.row x := by
    have := early _ ⟨x,dx,rfl⟩
    have ne : o.row x ≠ o.row v := fun h=>xv (o.unique x v h)
    omega
  exact opt f ⟨pf,(better.2 v lv).trans bv⟩ x ⟨dx,xv⟩ better
termination_by size G D

theorem firstExists (o : Order V) (c : Color V) (hf : PM G f) :
    ∃ b, PM G b ∧ score G c b=score G c f ∧ First G o c b := by
  obtain ⟨b,⟨hb,e⟩,lo⟩ := chooseFirst G o whole
    (fun p=>PM G p ∧ score G c p=score G c f) ⟨f,hf,rfl⟩
  exact ⟨b,hb,e,fun g hg eq x=>lo g ⟨hg,eq.trans e⟩ x trivial⟩

def pinLimit (n a L : Nat) :=
  chargeLimit (threshold a L+1) (gainLimit a L) + rate L L*n/a

def remaining (F : V → Prop) := fun i=>¬F i

structure Description (G : Graph V) (o : Order V) (c : Color V) (b : V → V)
    (a L j : Nat) (s : Color V) (F : V → Prop) : Prop where
  sign : Signed c s
  stable : Stable F b
  short : size G F ≤ pinLimit G.vs.length a L
  plan : Plan G o b s a j (remaining F)

/-- A description using only a single set of pins, one order cutoff and
one sign. It works on every stable subset left after the pins. -/
theorem shortDescription
    (o : Order V) (c : Color V) (hf : PM G f)
    (abig : 4 ≤ a) (lpos : 1 ≤ L) (level : G.vs.length ≤ 2^L) :
    ∃ b j s F, PM G b ∧ score G c b=score G c f ∧ Description G o c b a L j s F := by
  obtain ⟨b,hb,same,first⟩ := firstExists o c hf
  obtain ⟨j,s,S,goals⟩ := splitGoals (p:=threshold a L+1)
    (q:=gainLimit a L) hb first (by omega)
  have st : Stable (remaining S) b := fun i=>not_congr (goals.stable i)
  have le := boundSize G (remaining S)
  obtain ⟨Y,_,sy,price,plan⟩ := describeDomain hb abig lpos level goals
    (remaining S) st (fun _ h n=>n h) L (Nat.le_trans le level)
  refine ⟨b,j,s,eitherPart S Y,hb,same,goals.sign,eitherStable goals.stable sy,?_,?_⟩
  · have v : size G Y ≤ rate L L * G.vs.length / a := by
      apply (Nat.le_div_iff_mul_le (by omega : 0<a)).mpr
      rw [Nat.mul_comm]
      exact Nat.le_trans price (Nat.mul_le_mul_left _ le)
    exact Nat.le_trans (unionBound (fun _ h=>h)) (Nat.add_le_add goals.small v)
  · apply plan.restrict
    intro i h
    exact ⟨fun e=>h (.inl e),fun e=>h (.inr e)⟩

end
end Recovery

#print axioms Recovery.shortDescription
