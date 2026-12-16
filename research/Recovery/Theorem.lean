import Recovery.Decoder

/-! End-to-end statement for the abstract search on simple graphs.
The same decoder is used for all target values. -/
namespace Recovery
open CliqueCompletion Separator
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H P X Z S : V → Prop}
  {b f : V → V} {o : Order V} {s c : Color V} {a j k r L u : Nat}

structure Decoder (G : Graph V) (o : Order V) (c : Color V) (a : Nat)
    (known : (V → Prop) → Prop) where
  table : Color V → Nat → (V → Prop) → Nat → Prop
  valid : ∀ s j D, (∃ f, OnSet G D f) → Report G o c s a j known D (table s j D)

variable {known : (V → Prop) → Prop}

theorem existsDecoder (G : Graph V) (o : Order V) (c : Color V) (a : Nat)
    (ready : ∀ U, Easy G U a → known U) :
    Nonempty (Decoder G o c a known) := by
  have select (s : Color V) (j : Nat) (D : V → Prop) :
      ∃ W, (∃ f, OnSet G D f) → Report G o c s a j known D W := by
    by_cases feasible : ∃ f, OnSet G D f
    · obtain ⟨W,r⟩ := reportExists G o c s a j ready D feasible
      exact ⟨W,fun _=>r⟩
    exact ⟨fun _=>False,fun f=>False.elim (feasible f)⟩
  exact ⟨fun s j D=>(select s j D).choose,fun s j D=>(select s j D).choose_spec⟩

def edgeBudget (n a L : Nat) := min (n/2) (pinLimit n a L/2)

def Search (dec : Decoder G o c a known) (L t : Nat) :=
  ∃ (P : V → Prop) (p : V → V) (e j : Nat) (s : Color V),
    OnSet G P p ∧ size G P=2*e ∧ e ≤ edgeBudget G.vs.length a L ∧
    j ≤ G.vs.length ∧ Signed c s ∧ (∃ f, OnSet G (remaining P) f) ∧
    shiftList (value G P c p) (dec.table s j (remaining P)) t

theorem cutoff (plan : Plan G o b s a j D) (bounded : ∀ i, o.row i < k) :
    Plan G o b s a (min j k) D := by
  intro U sub su atom hard
  have get := plan U sub su atom hard
  refine ⟨?_,?_⟩
  · intro i h
    exact get.1 i ⟨h.1,by have := h.2.1; omega,h.2.2⟩
  · intro after
    apply get.2
    intro i h
    have := after i h
    have := bounded i
    omega

theorem wholeSplit (D : V → Prop) : Divide whole D (remaining D) :=
  ⟨fun i=>⟨fun _=>Classical.em (D i), fun _=>trivial⟩,fun _ p n=>n p⟩

theorem searchSound (dec : Decoder G o c a known) {t : Nat} (ok : Search dec L t) :
    ∃ f, PM G f ∧ score G c f=t := by
  obtain ⟨P,p,_,j,s,hp,_,_,_,_,feasible,v,hit,eq⟩ := ok
  have right := (dec.valid s j _ feasible).sound v hit
  obtain ⟨f,hf,e⟩ := putTogether (wholeSplit P) ⟨p,hp,rfl⟩ right
  exact ⟨f,⟨hf.1,fun i=>(hf.2 i trivial).1⟩,by rw [←onWhole,e,eq]⟩

theorem searchComplete (dec : Decoder G o c a known)
    (strict : Strict o) (bounded : ∀ i, o.row i < G.vs.length)
    (abig : 4 ≤ a) (lpos : 1 ≤ L) (level : G.vs.length ≤ 2^L)
    (hf : PM G f) : Search dec L (score G c f) := by
  obtain ⟨b,j,s,P,hb,eq,d⟩ := shortDescription o c hf abig lpos level
  have pinned := onRestriction hb d.stable
  have st : Stable (remaining P) b := fun i=>not_congr (d.stable i)
  have feasible : ∃ u, OnSet G (remaining P) u := ⟨b,onRestriction hb st⟩
  obtain ⟨e,cnt⟩ := pairedEven G b hb.1.1 P pinned.2
  let i := min j G.vs.length
  have out := dec.valid s i (remaining P) feasible
  have hit := out.recovers d.sign strict hb st (cutoff d.plan bounded)
  refine ⟨P,b,e,i,s,pinned,cnt,?_,Nat.min_le_right _ _,d.sign,feasible,
    value G (remaining P) c b,hit,?_⟩
  · have := d.short
    have := boundSize G P
    unfold edgeBudget
    omega
  · rw [←(wholeSplit P).valueEq,onWhole,eq]

/-- For every decoder satisfying the local rules and every target score t,
enumerating the budgeted trials succeeds exactly for attainable scores.
The score is twice the number of red edges. -/
theorem exactSearch (dec : Decoder G o c a known)
    (strict : Strict o) (bounded : ∀ i, o.row i < G.vs.length)
    (abig : 4 ≤ a) (lpos : 1 ≤ L) (level : G.vs.length ≤ 2^L) (t : Nat) :
    Search dec L t ↔ ∃ f, PM G f ∧ score G c f=t := by
  refine ⟨searchSound dec,?_⟩
  rintro ⟨f,hf,rfl⟩
  exact searchComplete dec strict bounded abig lpos level hf

end
end Recovery

#print axioms Recovery.existsDecoder
#print axioms Recovery.exactSearch
