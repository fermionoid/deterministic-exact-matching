import Recovery.Choices

/-! A mathematical decoder. Its inputs do not include the desired matching
or score. The known pieces use a complete list of attainable local values. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

def Complete (G : Graph V) (D : V → Prop) (c : Color V) (t : Nat) :=
  ∃ f, OnSet G D f ∧ value G D c f=t

def combineLists (E F : Nat → Prop) (z : Nat) := ∃ x y, E x ∧ F y ∧ x+y=z
def shiftList (price : Nat) (F : Nat → Prop) (z : Nat) := ∃ y, F y ∧ price+y=z
def above (b : V → V) (v : V) (D : V → Prop) := rest D (pairOf b v)

inductive Report (G : Graph V) (o : Order V) (c s : Color V)
    (a j : Nat) (known : (V → Prop) → Prop) : (V → Prop) → (Nat → Prop) → Prop where
  | retire {D A : V → Prop} {W : Nat → Prop}
      (sub : Inside A D) (sep : Separate G D A) (non : ∃ i,A i) (list : known A)
      (next : Report G o c s a j known (rest D A) W) :
      Report G o c s a j known D (combineLists (Complete G A c) W)
  | settle {D : V → Prop} {W : Nat → Prop} {v : V} {f : V → V}
      (hard : Hard G D a) (lead : Leads o D j v) (feasible : OnSet G D f)
      (best : Prefer G o D f v) (next : Report G o c s a j known (above f v D) W) :
      Report G o c s a j known D (shiftList (value G (pairOf f v) c f) W)
  | finish {D : V → Prop} {f : V → V}
      (hard : Hard G D a) (late : LateSet o D j)
      (feasible : OnSet G D f) (minimum : Cheapest G D s f) :
      Report G o c s a j known D (fun t=>t=value G D c f)

variable {known : (V → Prop) → Prop} {W : Nat → Prop} {v : V}
theorem pairInside (hv : D v) (hf : OnSet G D f) : Inside (pairOf f v) D :=
  fun _ hi=>hi.elim (fun e=>e.symm ▸ hv) (fun e=>e.symm ▸ (hf.2 v hv).2)

theorem pairClosed (inv : Inv f) (v : V) : Stable (pairOf f v) f := by
  unfold CliqueCompletion.Inv at inv
  intro i; unfold pairOf; grind

theorem hardOrList (G : Graph V) (D : V → Prop) (a : Nat) :
    Hard G D a ∨ ∃ A, Inside A D ∧ Separate G D A ∧ (∃ i,A i) ∧ Easy G A a := by
  by_cases h : ∃ A, Inside A D ∧ Separate G D A ∧ (∃ i,A i) ∧ Easy G A a
  · exact .inr h
  exact .inl fun A inc sep _ non easy=>h ⟨A,inc,sep,non,easy⟩

theorem reportExists (G : Graph V) (o : Order V) (c s : Color V)
    (a j : Nat) (ready : ∀ U, Easy G U a → known U)
    (D : V → Prop) (possible : ∃ f, OnSet G D f) :
    ∃ W, Report G o c s a j known D W := by
  obtain ⟨f,hf⟩ := possible
  rcases hardOrList G D a with hard|⟨A,sub,sep,non,easy⟩
  · rcases eitherLead D o j with ⟨v,lead⟩|late
    · obtain ⟨k,⟨p,hp,eq⟩,lo⟩ := leastNat
        (fun k=>∃ p, OnSet G D p ∧ o.priority v (p v)=k)
        (n:=o.priority v (f v)) ⟨f,hf,rfl⟩
      have best : Prefer G o D p v := by
        intro g hg
        rw [eq]; exact lo _ ⟨g,hg,rfl⟩
      have sub : Inside (above p v D) D := fun _ h=>h.1
      have lt : size G (above p v D) < size G D :=
        shrinkSize sub lead.1 (fun e=>e.2 (.inl rfl))
      have st : Stable (above p v D) p := restStable hp.stable (pairClosed hp.1.1 v)
      obtain ⟨W,tailPlan⟩ := reportExists G o c s a j ready (above p v D)
        ⟨p,hp.restrict sub st⟩
      exact ⟨_,Report.settle hard lead hp best tailPlan⟩
    · obtain ⟨k,⟨p,hp,eq⟩,lo⟩ := leastNat
        (fun k=>∃ p, OnSet G D p ∧ value G D s p=k)
        (n:=value G D s f) ⟨f,hf,rfl⟩
      have best : Cheapest G D s p := by
        intro g hg
        rw [eq]; exact lo _ ⟨g,hg,rfl⟩
      exact ⟨_,Report.finish hard late hp best⟩
  · have st := restStable hf.stable (sep _ hf)
    have rb := (divideRest sub).right
    have lt : size G (rest D A) < size G D := by
      obtain ⟨i,ai⟩ := non
      exact shrinkSize rb (sub i ai) (fun e=>e.2 ai)
    obtain ⟨W,tailPlan⟩ := reportExists G o c s a j ready _ ⟨f,hf.restrict rb st⟩
    exact ⟨_,Report.retire sub sep non (ready A easy) tailPlan⟩
termination_by size G D

theorem putTogether {w : Nat} (part : Divide D A B) (left : Complete G A c k)
    (right : Complete G B c w) : Complete G D c (k+w) := by
  obtain ⟨p,lp,ep⟩ := left
  obtain ⟨q,lq,eq⟩ := right
  obtain ⟨f,hf,la,rb⟩ := OnSet.glue part lp lq
  exact ⟨f,hf,by rw [part.valueEq,valueEq G A c la,valueEq G B c rb,ep,eq]⟩

theorem Report.sound (out : Report G o c s a j known D W) :
    ∀ t, W t → Complete G D c t := by
  induction out with
  | retire sub _ _ _ _ ih =>
    rintro _ ⟨k,t,left,right,rfl⟩
    exact putTogether (divideRest sub) left (ih t right)
  | @settle D W v f _ lead hf _ _ ih =>
    rintro _ ⟨t,next,rfl⟩
    have inside := pairInside lead.1 hf
    exact putTogether (divideRest inside)
      ⟨f,hf.restrict inside (pairClosed hf.1.1 _),rfl⟩ (ih t next)
  | finish _ _ hf _ =>
    rintro _ rfl; exact ⟨_,hf,rfl⟩

theorem Report.recovers (out : Report G o c s a j known D W)
    (sig : Signed c s) (strict : Strict o) (hb : PM G b) (sd : Stable D b)
    (plan : Plan G o b s a j D) : W (value G D c b) := by
  induction out with
  | @retire D A W sub sep _ _ _ ih =>
    have st := sep _ (onRestriction hb sd)
    have part := divideRest sub
    exact ⟨value G A c b,value G (rest D A) c b,⟨b,onRestriction hb st,rfl⟩,
      ih (restStable sd st) (plan.restrict part.right),(part.valueEq G c b).symm⟩
  | @settle D W v f hard lead hf best _ ih =>
    have first := (selectsOnHard hb D sd plan hard).1 v lead
    have same := choiceUnique strict (onRestriction hb sd) hf first best
    have inside := pairInside lead.1 hf
    have closed : Stable (pairOf f v) b := by
      have e : pairOf f v=pairOf b v := by unfold pairOf; rw [same]
      rw [e]; exact pairStable hb v
    have both (i : V) (e : pairOf f v i) : f i=b i := by
      rcases e with rfl|rfl
      · exact same
      · rw [hf.1.1,same,hb.1.1]
    have part := divideRest inside
    refine ⟨value G (above f v D) c b,ih (restStable sd closed) (plan.restrict part.right),?_⟩
    rw [valueEq G _ c both]
    exact (part.valueEq G c b).symm
  | finish hard late hf minimum =>
    exact (minimumValue sig (onRestriction hb sd) hf
      ((selectsOnHard hb _ sd plan hard).2 late) minimum).symm

end
end Recovery

#print axioms Recovery.Report.sound
#print axioms Recovery.Report.recovers
