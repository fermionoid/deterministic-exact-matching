import Recovery.Reserve

/-! Iteratively select the first short improvement which avoids previous pins. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {o : Order V} {c : Color V} {b : V → V}

def PrefixSafe (G : Graph V) (o : Order V) (b : V → V) (p j : Nat) (S : V → Prop) :=
  ∀ f, PM G f → Short G b f p → Agrees b f S → ¬Early o b f j

def Ready (G : Graph V) (o : Order V) (c : Color V) (b : V → V) (p q : Nat) :=
  ∃ (S : V → Prop) (j : Nat) (s : Color V),
    Signed c s ∧ Stable S b ∧ size G S ≤ (2*q-1)*(2*p) ∧ PrefixSafe G o b p j S ∧
    ((∀ i, o.row i < j) ∨
     ∃ A, Bounded p A ∧ A.length=q ∧ Bank G s b (fun f => Early o b f j) S A)

theorem top (G : Graph V) (o : Order V) : ∃ j, ∀ i, o.row i < j := by
  exact ⟨total G.vs o.row+1,fun i => Nat.lt_succ_of_le (totalTerm _ (G.full i))⟩

theorem oppositeTwice (s : Color V) : opposite (opposite s) = s := by
  cases s with
  | mk w sym unit zero =>
    unfold opposite
    congr 1
    funext u v
    have := unit u v
    by_cases eq : u=v
    · subst v; simp [zero]
    · simp [eq]; omega

theorem leastStep {S : V → Prop} {p j : Nat}
    (safe : PrefixSafe G o b p j S)
    (available : ∃ f x, PM G f ∧ Short G b f p ∧ Agrees b f S ∧ Improves o b f x) :
    ∃ f x, PM G f ∧ Short G b f p ∧ Agrees b f S ∧ Improves o b f x ∧
      j ≤ o.row x ∧ PrefixSafe G o b p (o.row x + 1) (fun i => S i ∨ diff b f i) := by
  obtain ⟨f0,x0,a0⟩ := available
  obtain ⟨m,⟨f,x,eq,hf,small,clear,better⟩,early⟩ :=
     leastNat (fun k => ∃ f x, o.row x=k ∧ PM G f ∧ Short G b f p ∧
               Agrees b f S ∧ Improves o b f x)
       (n:=o.row x0) ⟨f0,x0,rfl,a0⟩
  refine ⟨f,x,hf,small,clear,better,?_,?_⟩
  · exact Nat.le_of_not_lt (fun h => safe f hf small clear ⟨x,h,better⟩)
  intro g hg little both low
  obtain ⟨y,lim,yimp⟩ := low
  have clear' : Agrees b g S := fun i hi => both i (.inl hi)
  have lo := early (o.row y) ⟨g,y,rfl,hg,little,clear',yimp⟩
  have e : o.row x = o.row y := by omega
  have same : x=y := by
    exact o.unique x y e
  have a := better.1
  have b1 := yimp.1
  have b2 := both x (.inr (by unfold diff; grind))
  grind


theorem collectPrefix {p q : Nat} (hb : PM G b) (first : First G o c b)
    (S : V → Prop) (j : Nat) (A B : List Nat)
    (st : Stable S b) (safe : PrefixSafe G o b p j S)
    (ap : Bounded p A) (bp : Bounded p B)
    (pos : Bank G c b (fun f => Early o b f j) S A)
    (neg : Bank G (opposite c) b (fun f => Early o b f j) S B)
    (sa : A.length ≤ q) (sb : B.length ≤ q)
    (cap : A.length + B.length ≤ 2*q-1)
    (cost : size G S ≤ (A.length+B.length)*(2*p)) :
    Ready G o c b p q := by
  have sizeOk := Nat.le_trans cost (Nat.mul_le_mul_right _ cap)
  by_cases fullA : A.length=q
  · exact ⟨S,j,c,⟨.inl rfl⟩,st,sizeOk,safe,.inr ⟨A,ap,fullA,pos⟩⟩
  by_cases fullB : B.length=q
  · exact ⟨S,j,opposite c,⟨.inr rfl⟩,st,sizeOk,safe,.inr ⟨B,bp,fullB,neg⟩⟩
  by_cases h : ∃ f x, PM G f ∧ Short G b f p ∧ Agrees b f S ∧ Improves o b f x
  case neg =>
    obtain ⟨topRow,all⟩ := top G o
    refine ⟨S,topRow,c,⟨.inl rfl⟩,st,sizeOk,?_,.inl all⟩
    rintro f hf small clear ⟨x,_,better⟩
    exact h ⟨f,x,hf,small,clear,better⟩
  obtain ⟨f,x,hf,short,agree,improve,after,free⟩ := leastStep safe h
  let z := o.row x+1
  let U := fun i => S i ∨ diff b f i
  have early : Early o b f z := ⟨x,by unfold z; omega,improve⟩
  have le : j ≤ z := by unfold z; omega
  have wide : size G U ≤ (A.length+B.length+1)*(2*p) := by
    rw [Nat.succ_mul]
    exact Nat.le_trans (extendBound short S) (Nat.add_le_add_right cost _)
  have unchanged {s : Color V} {C : List Nat}
      (prev : Bank G s b (fun g => Early o b g j) S C) :
      Bank G s b (fun g => Early o b g z) U C :=
    expandBank prev (fun _ h => Or.inl h) (fun _ h => growEarly le h)
  have grow {s : Color V} {C : List Nat} {a : Nat}
      (prev : Bank G s b (fun g => Early o b g j) S C) (up : gain G s b f a) :
      Bank G s b (fun g => Early o b g z) U (a::C) :=
    newBank hb (expandBank prev (W:=S) (fun _ e=>e)
          (Q:=fun g=>Early o b g z) (fun _ e=>growEarly le e)) hf agree up early
          (fun _ h => compEarly early (.inr h))
  have st2 : Stable U b := stableExtend st hb hf
  by_cases gt : score G c b < score G c f
  · obtain ⟨v,vp,vc,g⟩ := existsGain hb hf short gt
    refine collectPrefix hb first U z (v::A) B st2 free ?_ bp (grow pos g)
      (unchanged neg) (by simp; omega) sb (by simp; omega) ?_
    · intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact e.symm ▸ And.intro vp vc
      · exact ap i e
    · rw [List.length_cons,Nat.add_right_comm A.length 1]
      exact wide
  · have notEqual : score G c f ≠ score G c b := fun eq => first f hf eq x improve
    have r1 := oppositeScore G c hb.2
    have r2 := oppositeScore G c hf.2
    have rev : score G (opposite c) b < score G (opposite c) f := by omega
    obtain ⟨v,vp,vc,g⟩ := existsGain hb hf short rev
    refine collectPrefix hb first U z A (v::B) st2 free ap ?_ (unchanged pos)
      (grow neg g) sa (by simp; omega) (by simp; omega) ?_
    · intro i hi
      rcases List.mem_cons.mp hi with e|e
      · exact e.symm ▸ And.intro vp vc
      · exact bp i e
    · rw [List.length_cons,←Nat.add_assoc]; exact wide
termination_by 2*q - (A.length+B.length)
decreasing_by all_goals simp only [List.length_cons]; omega

theorem prepare {p q : Nat} (hb : PM G b) (first : First G o c b) :
    Ready G o c b p q := by
  refine collectPrefix hb first (fun _ => False) 0 [] [] (by intro i; rfl)
    ?_ (by intro i h; simp at h) (by intro i h; simp at h)
    (emptyBank hb) (emptyBank hb) (by simp) (by simp) (by simp) ?_
  · rintro f _ _ _ ⟨x,lt,_⟩
    omega
  · simp [size,mass]

end
end Recovery
