import Recovery.Forcing

/-! The recovery condition is hereditary. It is tested on any remaining
atom after arbitrary additional deletions of reference pairs. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

def Leads (o : Order V) (U : V → Prop) (j : Nat) (v : V) :=
  U v ∧ o.row v < j ∧ ∀ i, U i → o.row v ≤ o.row i

def Favored (G : Graph V) (o : Order V) (b : V → V) (U : V → Prop) (v : V) :=
  ∀ f, PM G f → Outside b f U → o.priority v (b v) ≤ o.priority v (f v)

def LateSet (o : Order V) (U : V → Prop) (j : Nat) :=
  ∀ i, U i → j ≤ o.row i

def Decisive (G : Graph V) (o : Order V) (b : V → V) (s : Color V)
    (j : Nat) (U : V → Prop) :=
  (∀ v, Leads o U j v → Favored G o b U v) ∧
  (LateSet o U j → Optimal G U s b)

def Plan (G : Graph V) (o : Order V) (b : V → V) (s : Color V)
    (a j : Nat) (D : V → Prop) :=
  ∀ U, Inside U D → Stable U b → Atom G b U → ¬Easy G U a → Decisive G o b s j U

def Describe (G : Graph V) (o : Order V) (b : V → V) (s : Color V)
    (a j : Nat) (D : V → Prop) (k : Nat) :=
  ∃ F, Inside F D ∧ Stable F b ∧ a*size G F ≤ k ∧ Plan G o b s a j (rest D F)

theorem Inside.thenIn (u : Inside U A) (d : Inside A D) :
    Inside U D := fun i h=>d i (u i h)

theorem Plan.restrict (h : Plan G o b s a j D) (sub : Inside A D) :
    Plan G o b s a j A := fun _ u=>h _ (u.thenIn sub)

theorem eitherLead (D : V → Prop) (o : Order V) (j : Nat) :
    (∃ v, Leads o D j v) ∨ LateSet o D j := by
  by_cases lt : ∃ v, D v ∧ o.row v < j
  · obtain ⟨i,di,hi⟩ := lt
    obtain ⟨k,⟨v,dv,e⟩,early⟩ :=
      leastNat (fun k=>∃ u,D u ∧ o.row u=k) (n:=o.row i) ⟨i,di,rfl⟩
    have := early _ ⟨i,di,rfl⟩
    exact .inl ⟨v,dv,by omega,fun x dx=>e ▸ early _ ⟨x,dx,rfl⟩⟩
  exact .inr fun i di=>Nat.le_of_not_lt (fun e=>lt ⟨i,di,e⟩)

theorem DescribedSmall (small : size G D ≤ a) :
    Describe G o b s a j D k := by
  refine ⟨fun _=>False,by intro i; simp,by intro i; rfl,by simp [size,mass],?_⟩
  intro U sub _ _ no
  exact False.elim (no (.inl (Nat.le_trans (subSize (fun i h=>(sub i h).1)) small)))

theorem Describe.weaken (h : Describe G o b s a j D k) (le : k ≤ r) :
    Describe G o b s a j D r := by
  obtain ⟨F,z,st,cost,plan⟩ := h
  exact ⟨F,z,st,Nat.le_trans cost le,plan⟩

theorem describeMin (late : LateSet o D j) (hb : PM G b)
    (sd : Stable D b) (close : NearOpt G D a L s b) :
    Describe G o b s a j D (2*(L+1)*size G D) := by
  obtain ⟨F,sub,st,cost,opt⟩ := forceNear hb sd close
  refine ⟨F,sub,st,cost,?_⟩
  intro U du _ _ _
  refine ⟨?_,fun _=>opt.restrict du⟩
  intro v h
  exact False.elim (Nat.not_lt_of_ge (late v (du v h.1).1) h.2.1)

def pairOf (b : V → V) (v : V) := fun i=>i=v ∨ i=b v

theorem pairStable (hb : PM G b) (v : V) : Stable (pairOf b v) b := by
  have inv := hb.1.1
  unfold CliqueCompletion.Inv at inv
  intro i; unfold pairOf; grind

theorem describeFirst {v : V} (lead : Leads o D j v) (first : Favored G o b D v)
    (tailPlan : Describe G o b s a j (rest D (pairOf b v)) k) :
    Describe G o b s a j D k := by
  obtain ⟨F,sub,st,cost,plan⟩ := tailPlan
  refine ⟨F,fun i h=>(sub i h).1,st,cost,?_⟩
  intro U du su atom hard
  have ud : Inside U D := fun i e=>(du i e).1
  by_cases uv : U v
  · refine ⟨?_,fun late=>False.elim (Nat.not_lt_of_ge (late v uv) lead.2.1)⟩
    intro i head
    have eq := o.unique i v (Nat.le_antisymm (head.2.2 v uv) (lead.2.2 i (ud i head.1)))
    rw [eq]
    exact fun f hf fo=> first _ hf (restrictOutside ud fo)
  · apply plan U _ su atom hard
    intro i ui
    have nb : ¬U (b v) := mt (su v).mp uv
    exact ⟨⟨ud i ui,by unfold pairOf; grind⟩,(du i ui).2⟩

theorem describeSplit (sep : Divide D A B) (free : FreePart G b D A)
    (left : Describe G o b s a j A k) (right : Describe G o b s a j B r) :
    Describe G o b s a j D (k+r) := by
  obtain ⟨Y,ya,sy,cy,py⟩ := left
  obtain ⟨W,wb,sw,cw,pw⟩ := right
  refine ⟨eitherPart Y W,fun i h=>(sep.eqv i).mpr (h.imp (ya i) (wb i)),
    eitherStable sy sw,?_,?_⟩
  · have u : size G (eitherPart Y W) ≤ size G Y + size G W := unionBound (fun _ d=>d)
    exact Nat.le_trans (Nat.mul_le_mul_left a u) (by rw [Nat.mul_add]; omega)
  intro U su st atom hard
  have sub : Inside U D := fun i d=>(su i d).1
  rcases atom.side sub free with ua|ub
  · exact py U (fun i d=>⟨ua i d,fun y=>(su i d).2 (.inl y)⟩) st atom hard
  · rw [sep.complement] at ub
    exact pw U (fun i d=>⟨ub i d,fun w=>(su i d).2 (.inr w)⟩) st atom hard

theorem describeWall {C : V → V → Prop} {fee : Nat} (hb : PM G b) (sd : Stable D b)
    (split : PinSplit G D a b u P X Z C) (price : a * size G P ≤ fee)
    (ih : Describe G o b s a j (rest (rest D P) (region X Z C)) k) :
    Describe G o b s a j D (fee+k) := by
  obtain ⟨Y,sub,st,cost,plan⟩ := ih
  have inside : Inside Y D := fun i h=>(sub _ h).1.1
  refine ⟨eitherPart P Y,fun i h=>h.elim (split.support i) (inside i),
    eitherStable split.fixed st,?_,?_⟩
  · have u : size G (eitherPart P Y) ≤ size G P+size G Y := unionBound (fun _ d=>d)
    exact Nat.le_trans (Nat.mul_le_mul_left a u) (by rw [Nat.mul_add]; exact Nat.add_le_add price cost)
  intro U du su atom hard
  have up : Inside U (rest D P) :=
    fun i h=>⟨(du i h).1,fun e=>(du i h).2 (.inl e)⟩
  have base := restStable sd split.fixed
  rcases atom.side up (split.solve.free base) with slots|other
  · exact False.elim (hard (split.solve.hereditary hb base su slots atom))
  exact plan U (fun i h=>⟨other i h,fun e=>(du i h).2 (.inr e)⟩) su atom hard

end
end Recovery
