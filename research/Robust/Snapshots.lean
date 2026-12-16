import Robust.Bipartite

/-! An interpolation table can be certified by full matchings and by
nearest completions of partial matchings with the prescribed cost. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {J : Graph V} {l t : Int} {Q : Int → Prop}

theorem compatible {D : V → Prop} {p : V → V} {x y : V}
    (o : Mode G) (b : V → V) (hb : OnSet G D b) (hp : Two G D p x y) : o.ok x y := by
  let z := b x
  have dx := hp.first
  have dy := hp.second
  have xy := hp.distinct
  have dz : D z := (hb.2 x dx).2
  have zx : z≠x := (hb.2 x dx).1
  have exz : G.edge x z := (hb.1.2 x).resolve_left zx
  by_cases zy : z=y
  · exact o.edge x y (zy ▸ exz)
  have invb := hb.1.1
  have invp := hp.legal.1
  unfold CliqueCompletion.Inv at invb invp
  have bx : b x=z := rfl
  have px := hp.px
  have py := hp.py
  have pz : p z≠z := fun e=>((hp.holes z dz).mp e).elim zx zy
  have vz := (hp.stable z).mpr dz
  let A := fun i=>D i ∧ i≠x ∧ i≠z
  have small : size G A<size G D := shrinkSize (fun _ h=>h.1) dx (by simp [A])
  have stable : Stable A b := by
    intro i
    have := hb.stable i
    unfold A;grind
  have next : Two G A (part p A) (p z) y := by
    refine ⟨partLegal hp.legal A,partStable p A,?_,?_,by grind,?_⟩
    · unfold A;grind
    · unfold A;grind
    · intro i ai
      have := hp.holes i ai.1
      have := hp.stable i
      unfold part A at *;grind
  have rest := compatible o b (hb.restrict (fun _ h=>h.1) stable) next
  exact o.step _ _ z _ rest (G.sym ((hp.legal.2 z).resolve_left pz)) (G.sym exz)
termination_by size G D

def Permitted (G : Graph V) (D : V → Prop) (p : V → V) :=
  ∀ i, D i → p i≠i → ∃ f, OnSet G D f ∧ f i=p i

def Nearest (G : Graph V) (D : V → Prop) (p q : V → V) :=
  OnSet G D q ∧ ∀ f, OnSet G D f → localChanges G D p q ≤ localChanges G D p f

def Snapshot (G : Graph V) (D : V → Prop) (c : Color V) (Q : Int → Prop) (u : Int) :=
  Q u ∨ ∃ p x y q, Two G D p x y ∧ Permitted G D p ∧ amount G D c p=u ∧
    Nearest G D p q ∧ Q (amount G D c q)

structure Tour (G : Graph V) (D : V → Prop) (c : Color V) (Q : Int → Prop) : Prop where
  sound : ∀ u, Q u → Attains G D c u
  extreme : ∀ p s, OnSet G D p → Signed c s →
    (∀ q, OnSet G D q → amount G D s p ≤ amount G D s q) → Q (amount G D c p)
  passage : ∀ p q, OnSet G D p → OnSet G D q →
    ∀ u, amount G D c p ≤ u → u ≤ amount G D c q → Snapshot G D c Q u

theorem supportedScore (c : Color V) (hp : Legal G p) (st : Stable D p) :
    2*amount G D c p = value G D c p := by
  have val : value G D c p=score G c (part p D) := by
    apply changeTotal
    intro i _
    by_cases di : D i
    · simp [atVertex,part,di,(st i).mpr di]
    · simp [atVertex,part,di,c.zero]
  have z := twice c (partLegal hp D)
  unfold weight at z
  unfold amount;rw [val];exact z

theorem priceDistance (G : Graph V) (c : Color V) (D : V → Prop) (p q : V → V) :
    value G D c p ≤ value G D c q + localChanges G D p q := by
  unfold value bill selected localChanges size mass
  rw [←addTotal]
  apply lessTotal
  intro i _
  by_cases di : D i
  · by_cases same : q i = p i
    · simp [di,same]
    · simp [di,same]
      have := c.unit i (p i)
      omega
  · simp [di]

theorem changesRev (G : Graph V) (D : V → Prop) (p q : V → V) :
    localChanges G D p q=localChanges G D q p :=
  sameSize (fun _=>and_congr_right (fun _=>ne_comm))

theorem keepPairs (e : EquivalentOn G J D) (hp : Legal G p) (st : Stable D p)
    (allowed : Permitted G D p) : Legal J (part p D) := by
  refine ⟨(partLegal hp D).1,?_⟩
  intro i
  by_cases di : D i
  · rw [show part p D i=p i from by simp [part,di,(st i).mpr di]]
    by_cases hole : p i=i
    · exact .inl hole
    obtain ⟨f,hf,eq⟩ := allowed i di hole
    rw [←eq];exact .inr (e.all f hf i di)
  exact .inl (part_outside _ _ i di)

theorem project (e : EquivalentOn G J D) (hf : OnSet G D f) : OnSet J D (part f D) := by
  refine ⟨keepPairs e hf.1 hf.stable (fun i _ _=>⟨f,hf,rfl⟩),?_⟩
  intro i di
  rw [show part f D i=f i by simp [part,di,(hf.2 i di).2]]
  exact hf.2 i di

theorem onOld (e : EquivalentOn G J D) (hf : OnSet J D f) : OnSet G D f :=
  ⟨⟨hf.1.1,fun i=>(hf.1.2 i).imp_right (e.sub _ _)⟩,hf.2⟩

theorem onPart (G : Graph V) (st : Stable D p) (s : Color V) :
    amount G D s (part p D)=amount G D s p :=
  amountAgree G s (fun i di=>by simp [part,di,(st i).mpr di])

theorem snapClose (e : EquivalentOn G J D)
    {tag : Mode J} (fast : Fast J D tag R 0)
    (hg : OnSet G D f) (snap : Snapshot G D c Q t) :
    ∃ u,Q u ∧ t-R ≤ u ∧ u ≤ t+R := by
  rcases snap with hit|⟨p,x,y,q,two,can,eq,near,got⟩
  · exact ⟨t,hit,by omega,by omega⟩
  have ne : Two J D (part p D) x y := by
    refine ⟨keepPairs e two.legal two.stable can,partStable _ _,two.first,two.second,two.distinct,?_⟩
    intro i di
    simp [part,di,(two.stable i).mpr di,two.holes i di]
  have ok := compatible tag _ (project e hg) ne
  obtain ⟨m,hm,dist⟩ := fast D (fun _ a=>a) (by omega) _ _ _ ne ok
  have v : localChanges G D p m=localChanges J D (part p D) m := by
    unfold localChanges
    rw [e.sizeEq]
    apply sameSize
    intro i
    exact and_congr_right (fun h=>by simp [part,h,(two.stable i).mpr h])
  have lim := near.2 m (onOld e hm)
  rw [v] at lim
  have hi := priceDistance G c D q p
  rw [changesRev] at hi
  have lo := priceDistance G c D p q
  have := supportedScore c two.legal two.stable
  have := amountTwice c near.1
  exact ⟨_,got,by omega,by omega⟩


theorem Tour.mesh (tr : Tour G D c Q) (e : EquivalentOn G J D) : Mesh J D c Q := by
  constructor
  · intro u wu
    obtain ⟨p,hp,eq⟩ := tr.sound u wu
    exact ⟨_,project e hp,by rw [e.costEq,onPart G hp.stable,eq]⟩
  · intro p s hp sig opt
    rw [e.costEq]
    apply tr.extreme p s (onOld e hp) sig
    intro q hq
    have := opt _ (project e hq)
    rw [e.costEq,e.costEq,onPart G hq.stable] at this
    exact this
  · intro tag R fast f p hf hp lo hi left right wide
    rw [e.costEq] at left right
    have walk := tr.passage f p (onOld e hf) (onOld e hp) (lo+R) (by omega) (by omega)
    obtain ⟨u,here,low,high⟩ := snapClose e fast (onOld e hf) walk
    exact ⟨u,here,by omega,by omega⟩

/-- Tables produced by taking the sumset across independent components
satisfy the sampling hypothesis as soon as each table has a tour certificate. -/
theorem toursGiveSamples {L : Table V} (tr : ∀ D,Tour G D c (L D))
    (factor : ∀ D A B, Divide D A B → Separate G D A → ∀ u v,
    L A u → L B v → L D (u+v)) : Samples G c L :=
  ⟨fun _ D e=>(tr D).mesh e,factor⟩


end
end Robust
