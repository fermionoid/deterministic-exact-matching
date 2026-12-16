import Recovery.Prefix

/-! The two parts of the priority rule after a bounded set of pins.
The short alternatives may be arbitrary disjoint changes of a matching. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {o : Order V} {c : Color V} {b : V → V}
  {p q : Nat}

def chargeLimit (p q : Nat) := (2*q-1)*(2*p)+(p-1)*(2*q)

structure Objectives (G : Graph V) (o : Order V) (c : Color V)
    (b : V → V) (p q j : Nat) (s : Color V) (S : V → Prop) : Prop where
  sign : Signed c s
  stable : Stable S b
  small : size G S ≤ chargeLimit p q
  order : PrefixSafe G o b p j S
  optimum : ∀ f, PM G f → Short G b f q → Agrees b f S → Late o b f j →
                score G s b ≤ score G s f

theorem collectSuffix {A : List Nat} {S : V → Prop} {j : Nat} {s : Color V}
    (hb : PM G b) (first : First G o c b) (pp : 1 ≤ p)
    (sign : Signed c s) (frozen : Stable S b) (small : size G S ≤ (2*q-1)*(2*p))
    (safe : PrefixSafe G o b p j S) (ap : Bounded p A) (long : A.length=q)
    (pos : Bank G s b (fun u => Early o b u j) S A)
    (W : V → Prop) (B : List Nat)
    (dis : ∀ i, S i → ¬W i)
    (st : Stable W b) (bp : Bounded q B)
    (neg : Bank G (opposite s) b (fun u => Late o b u j) W B)
    (cap : size G W ≤ B.length*(2*q)) :
    ∃ F, Objectives G o c b p q j s F := by
  have shortB : B.length < p := by
    apply Nat.lt_of_not_ge
    exact fun ge => zeroSumImpossible hb first sign pp pos neg dis ap bp (by omega) ge
  let F := fun i => S i ∨ W i
  by_cases existsF : ∃ f, PM G f ∧ Short G b f q ∧ Agrees b f F ∧
      Late o b f j ∧ score G s f < score G s b
  case neg =>
    refine ⟨F,sign,(fun i => or_congr (frozen i) (st i)),?_,?_,?_⟩
    · have lim := Nat.le_trans cap (Nat.mul_le_mul_right (2*q) (by omega : B.length ≤ p-1))
      exact Nat.le_trans (unionBound (A:=S) (B:=W) (fun _ h=>h)) (Nat.add_le_add small lim)
    · intro f hf change agree
      exact safe f hf change (fun i h => agree i (.inl h))
    · intro f hf change agree late
      exact Nat.le_of_not_lt fun lt => existsF ⟨f,hf,change,agree,late,lt⟩
  obtain ⟨f,hf,change,agree,late,lt⟩ := existsF
  have positive : score G (opposite s) b < score G (opposite s) f := by
    have := oppositeScore G s hb.2
    have := oppositeScore G s hf.2
    omega
  obtain ⟨v,vp,vq,g⟩ := existsGain hb hf change positive
  let T := fun i => W i ∨ diff b f i
  have combined : Bank G (opposite s) b (fun u => Late o b u j) T (v::B) := by
    apply newBank hb neg hf (fun i hi=>agree i (.inr hi)) g late
    intro u late' i hi
    rw [compRight _ _ _ (late i hi),late' i hi]
  refine collectSuffix hb first pp sign frozen small safe ap long pos T (v::B)
    ?_ (stableExtend st hb hf) ?_ combined ?_
  · intro i si
    exact fun t => t.elim (dis i si) (fun d => d (agree i (.inl si)))
  · intro i hi
    rcases List.mem_cons.mp hi with h|h
    · exact h.symm ▸ And.intro vp vq
    · exact bp i h
  · rw [List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (extendBound change W) (Nat.add_le_add_right cap _)
termination_by p - B.length

/-- The simultaneous short-exchange conditions with the pin bound.
The bound here counts endpoints, twice the number of pinned matching edges. -/
theorem splitGoals (hb : PM G b) (first : First G o c b) (pp : 1 ≤ p) :
    ∃ j s S, Objectives G o c b p q j s S := by
  obtain ⟨S,j,s,sign,st,small,safe,caseS⟩ := prepare (p:=p) (q:=q) hb first
  rcases caseS with all|⟨A,ap,long,pos⟩
  · refine ⟨j,s,S,sign,st,Nat.le_trans small (Nat.le_add_right _ _),safe,?_⟩
    intro f _ _ _ late
    have eq : f=b := funext (fun i => late i (all i))
    rw [eq]; exact Nat.le_refl _
  · obtain ⟨F,hF⟩ := collectSuffix hb first pp sign st small safe ap long pos
        (fun _ => False) [] (by simp) (by intro i; rfl)
        (by intro i h; simp at h) (emptyBank hb) (by simp [size,mass])
    exact ⟨j,s,F,hF⟩

end
end Recovery

#print axioms Recovery.splitGoals
#print axioms Recovery.suffixGap
