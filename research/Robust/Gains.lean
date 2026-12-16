import Robust.Generation

/-! Whole matching changes supported on a vertex set. Costs use the number
of red edges, including signed differences in either direction. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

def change (G : Graph V) (c : Color V) (b p : V → V) := weight G c p - weight G c b

def Realizes (G : Graph V) (c : Color V) (b : V → V) (W : V → Prop) (v : Int) :=
  ∃ p, PM G p ∧ Outside b p W ∧ change G c b p=v

variable {v w : Int}

theorem includes {f : V → V} (fo : Outside b f D) :
    Inside (diff b f) D := fun i h=>Classical.byContradiction (fun t=>h (fo i t))

theorem atDiff (b p : V → V) : Outside b p (diff b p) :=
  fun _ h=>Classical.byContradiction h

theorem zeroChange (hb : PM G b) (c : Color V) (W : V → Prop) :
    Realizes G c b W 0 := ⟨b,hb,fun _ _=>rfl,by simp [change]⟩

theorem Realizes.enlarge (ok : Realizes G c b W v) (sub : Inside W U) :
    Realizes G c b U v := by
  obtain ⟨f,hf,fo,e⟩ := ok
  exact ⟨f,hf,restrictOutside sub fo,e⟩

theorem Realizes.add (hb : PM G b) (left : Realizes G c b W v)
    (right : Realizes G c b U w) (dis : ∀ i,W i → ¬U i) :
    Realizes G c b (eitherPart W U) (v+w) := by
  obtain ⟨p,hp,po,e⟩ := left
  obtain ⟨q,hq,qo,d⟩ := right
  have law : ∀ i, diff b p i → q i=b i := fun i h=>qo i (dis i (includes po i h))
  have ok := compOk hb hp hq law
  refine ⟨_,ok,?_,?_⟩
  · intro i n
    rw [compRight b p q (po i (fun h=>n (.inl h))),qo i (fun h=>n (.inr h))]
  have sum := compScores G c law
  have := twice c hp.1
  have := twice c hq.1
  have := twice c ok.1
  have := twice c hb.1
  unfold change at *
  omega

theorem diffUpper (G : Graph V) (c : Color V) (p q : V → V) :
    score G c p ≤ score G c q+size G (diff q p) := by
  unfold score size mass
  rw [←addTotal]
  apply lessTotal
  intro i _
  by_cases h : diff q p i
  · rw [yes h]
    have := c.unit i (p i)
    unfold atVertex;omega
  · have same : p i=q i := Classical.byContradiction h
    simp [same,atVertex]

theorem changedAbove (hb : PM G b) (hp : PM G p) (c : Color V) (little : Short G b p r) :
    (change G c b p).natAbs ≤ r := by
  have hi := diffUpper G c p b
  have lo := diffUpper G c b p
  have eq : diff p b=diff b p := funext fun i=>propext ne_comm
  rw [eq] at lo
  have := twice c hb.1
  have := twice c hp.1
  unfold Short at little
  unfold change;omega

theorem eitherCount (G : Graph V) (W A : V → Prop) :
    size G (eitherPart W A) ≤ size G W+size G A := unionBound (fun _ h=>h)

theorem shortStep {P : V → Prop} (out : Outside b p (rest D P)) :
    Inside (diff b p) D ∧ ∀ i, P i → ¬diff b p i :=
  ⟨fun i h=>(includes out i h).1,fun i e t=>(includes out i t).2 e⟩

theorem remainIn (D P : V → Prop) : Inside (rest D P) D := fun _ h=>h.1

theorem remainingCost (sub : Inside P D) :
    size G D=size G P+size G (rest D P) := (divideRest sub).count G

end
end Robust
