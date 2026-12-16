import Robust.Components

/-! Between two full matchings of integral costs every intermediate
integer is met by a full or two-hole matching using only their edges. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {t : Int}

def limited (G : Graph V) (b f : V → V) : Graph V where
  vs := G.vs
  unique := G.unique
  full := G.full
  edge i j := G.edge i j ∧ (b i=j ∨ f i=j) ∧ (b j=i ∨ f j=i)
  sym := fun h=>⟨G.sym h.1,h.2.2,h.2.1⟩

def SomeStage (G : Graph V) (c : Color V) (t : Int) :=
  ∃ p, Legal G p ∧ weight G c p=t ∧ (Full p ∨ ∃ x y, Pair p x y)

theorem passes (hb : PM G b) (hf : PM G f)
    (left : weight G c b ≤ t) (right : t ≤ weight G c f) : SomeStage G c t := by
  by_cases start : weight G c b=t
  · exact ⟨b,hb.1,start,.inl hb.2⟩
  apply Classical.byContradiction
  intro missing
  let low := fun p=>weight G c p<t
  have rule : Rules G whole (unrestricted G) b low (fun p _ _=>low p) := by
    constructor
    · intro p x hp _ _ _ prev
      have := cutPrice c hp.1 (hp.2 x)
      unfold low at *
      omega
    · intro p x y z e _ _ edge xz zy fresh prev
      have u := pivotChange e edge xz fresh hb c
      have v := pivotStep e (D:=whole) (by intro; rfl) trivial edge xz zy fresh hb
      have := c.unit x z
      have neq : weight G c (pivot p x z)≠t := fun eq=>
        missing ⟨_,v.legal,eq,.inr ⟨_,_,v.ends⟩⟩
      unfold low at *
      omega
    · intro p x y e _ edge prev
      have u := joinPrice c e.legal e.ends.1 e.left e.right edge
      have v := (closeStep e edge).1
      have neq : weight G c (join p x y)≠t := fun eq=>
        missing ⟨_,v.1,eq,.inl v.2⟩
      have := c.unit x y
      unfold low at *
      omega
  have h := rule.run hb (by intro; rfl) hf (by simp [Outside,whole]) (by unfold low;omega)
  unfold low at h;omega

theorem twoChoices (hb : PM G b) (hf : PM G f)
    (left : weight G c b ≤ t) (right : t ≤ weight G c f) :
    ∃ p, Legal G p ∧ weight G c p=t ∧ (Full p ∨ ∃ x y, Pair p x y) ∧ Choices b f p := by
  let J := limited G b f
  have base : PM J b := ⟨⟨hb.1.1,fun i=>.inr ⟨fullEdge hb i,.inl rfl,.inl (hb.1.1 i)⟩⟩,hb.2⟩
  have last : PM J f := ⟨⟨hf.1.1,fun i=>.inr ⟨fullEdge hf i,.inr rfl,.inr (hf.1.1 i)⟩⟩,hf.2⟩
  obtain ⟨p,hp,eq,tag⟩ := passes base last (c:=c) (t:=t) left right
  refine ⟨p,⟨hp.1,fun i=>(hp.2 i).imp_right (fun e=>e.1)⟩,eq,tag,?_⟩
  intro i
  rcases hp.2 i with hi|hi
  · exact .inl hi
  · exact .inr (hi.2.1.imp Eq.symm Eq.symm)

theorem downOn (hf : OnSet G D f) : PM (induce G D) (down f hf.stable) :=
  ⟨downLegal hf.1 _,fun i e=>(hf.2 i.val i.property).1 (congrArg Subtype.val e)⟩

theorem downAmount (hf : OnSet G D f) (c : Color V) :
    weight (induce G D) (restrictColor c D) (down f hf.stable) = amount G D c f := by
  have val : score (induce G D) (restrictColor c D) (down f hf.stable)=value G D c f := by
    apply onSubset
    · intro i di; simp [atVertex,down,restrictColor,di]
    · intro i di; simp [di]
  unfold weight amount;rw [val]

theorem liftPartial {q : Subtype D → Subtype D} (h : Legal (induce G D) q) :
    Legal G (lift id q) ∧ Stable D (lift id q) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    by_cases di : D i
    · rw [onDomain _ _ di,onDomain _ _ (q ⟨i,di⟩).property,h.1]
    · simp [offDomain _ _ di]
  · intro i
    by_cases di : D i
    · rw [onDomain _ _ di]
      exact (h.2 ⟨i,di⟩).imp (congrArg Subtype.val) id
    · exact .inl (offDomain _ _ di)
  · intro i
    by_cases di : D i
    · rw [onDomain _ _ di];exact iff_of_true (q ⟨i,di⟩).property di
    · rw [offDomain _ _ di];rfl

theorem liftAmount (G : Graph V) (c : Color V) (q : Subtype D → Subtype D) :
    amount G D c (lift id q) = weight (induce G D) (restrictColor c D) q := by
  have val : score (induce G D) (restrictColor c D) q=value G D c (lift id q) := by
    apply onSubset
    · intro i hi; simp [onDomain _ _ hi,atVertex,restrictColor,hi]
    · intro i di; simp [di]
  unfold weight amount;rw [val]

theorem intermediate (hb : OnSet G D b) (hf : OnSet G D f) (left : amount G D c b≤t)
    (right : t≤amount G D c f) :
    ∃ p, amount G D c p=t ∧ Permitted G D p ∧ (OnSet G D p ∨ ∃ x y, Two G D p x y) := by
  obtain ⟨q,hq,eq,tag,uses⟩ := twoChoices (downOn hb) (downOn hf) (t:=t)
    (c:=restrictColor c D) (by rwa [downAmount]) (by rwa [downAmount])
  obtain ⟨legal,stable⟩ := liftPartial hq
  refine ⟨lift id q, (liftAmount _ _ _).trans eq,?_,?_⟩
  · intro i di diff
    rw [onDomain _ _ di] at diff ⊢
    rcases uses ⟨i,di⟩ with e|e|e
    · exact False.elim (diff (congrArg Subtype.val e))
    · exact ⟨b,hb,congrArg Subtype.val e.symm⟩
    · exact ⟨f,hf,congrArg Subtype.val e.symm⟩
  · rcases tag with full|⟨x,y,pair⟩
    · refine .inl ⟨legal,?_⟩
      intro i di;rw [onDomain _ _ di]
      exact ⟨fun e=>full ⟨i,di⟩ (Subtype.ext e),(q ⟨i,di⟩).property⟩
    · refine .inr ⟨x.val,y.val,legal,stable,x.property,y.property,fun e=>pair.1 (Subtype.ext e),?_⟩
      intro i di;rw [onDomain _ _ di]
      simpa only [Subtype.ext_iff] using pair.2 ⟨i,di⟩

end
end Robust
