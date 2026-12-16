import Robust.Robust

/-! Combine successful vertex sets across independent components. Edges
that occur in no local perfect matching may be discarded. -/
namespace Robust
open CliqueCompletion Separator Recovery
noncomputable section
open Classical
variable {V : Type} {G : Graph V} {D A B U H E S F W P : V → Prop}
  {b f p q : V → V} {c s : Color V} {x y z : V} {R h a j k r : Nat}
variable {o : Mode G} {T : Int → Prop}

variable {L : Table V} {J : Graph V} {i j₀ : Int}

structure EquivalentOn (G J : Graph V) (D : V → Prop) : Prop where
  same : J.vs=G.vs
  sub : ∀ i j,J.edge i j → G.edge i j
  all : ∀ f,OnSet G D f → ∀ i,D i → J.edge i (f i)

theorem EquivalentOn.refl (G : Graph V) (D : V → Prop) : EquivalentOn G G D :=
  ⟨rfl,fun _ _ h=>h,fun _ hp i di=>(hp.1.2 i).resolve_left (hp.2 i di).1⟩

theorem EquivalentOn.sizeEq (e : EquivalentOn G J D) (A : V → Prop) :
    size J A=size G A := by unfold size;rw [e.same]

theorem EquivalentOn.costEq (e : EquivalentOn G J D) (A : V → Prop) (c : Color V)
    (p : V → V) : amount J A c p=amount G A c p := by
  unfold amount value bill selected; rw [e.same]

theorem EquivalentOn.occurs (e : EquivalentOn G J D) (h : Attains J A c i) :
    Attains G A c i := by
  obtain ⟨f,hf,v⟩ := h
  refine ⟨f,⟨⟨hf.1.1,fun u=>(hf.1.2 u).imp_right (e.sub _ _)⟩,hf.2⟩,?_⟩
  rwa [←e.costEq]

theorem EquivalentOn.shrink (e : EquivalentOn G J D) (hb : PM G b)
    (sd : Stable D b) (sub : Inside A D) (sa : Stable A b) :
    EquivalentOn G J A := by
  refine ⟨e.same,e.sub,?_⟩
  intro p hp i ai
  have h := restStable sd sa
  obtain ⟨q,hq,aq,_⟩ := OnSet.glue (divideRest sub) hp (onRestriction hb h)
  rw [←aq i ai]
  exact e.all q hq i (sub i ai)

structure Samples (G : Graph V) (c : Color V) (L : Table V) : Prop where
  mesh : ∀ J D, EquivalentOn G J D → Mesh J D c (L D)
  product : ∀ D A B, Divide D A B → Separate G D A → ∀ u v,
    L A u → L B v → L D (u+v)

theorem Samples.direct (test : Samples G c L) (hb : PM G b) (sd : Stable D b)
    (fast : Fast G D o R (tolerance R)) : Hit G D b c L (budget R) :=
  robustRecovery hb sd (fun A _ _=>test.mesh _ A (EquivalentOn.refl G A)) fast

theorem Samples.filtered (test : Samples G c L) (hb : PM G b) (sd : Stable D b)
    (e : EquivalentOn G J D) (hj : PM J b) {tag : Mode J}
    (fast : Fast J D tag R (tolerance R)) : Hit G D b c L (budget R) := by
  have pay : Menus J D b c L := fun A sub sa=>test.mesh _ A (e.shrink hb sd sub sa)
  obtain ⟨W,v,inc,st,cost,get,post⟩ := robustRecovery hj sd pay fast
  rw [e.sizeEq] at cost
  rw [e.costEq] at post
  exact ⟨W,v,inc,st,cost,e.occurs get,post⟩

theorem Hit.weaken (h : Hit G D b c L a) (le : a≤k) : Hit G D b c L k := by
  obtain ⟨W,t,s,m,d,w,hit⟩ := h
  exact ⟨W,t,s,m,Nat.le_trans d le,w,hit⟩

theorem attainJoin (part : Divide D A B) (left : Attains G A c i)
    (right : Attains G B c j₀) : Attains G D c (i+j₀) := by
  obtain ⟨p,lp,pa⟩ := left
  obtain ⟨q,lq,qb⟩ := right
  obtain ⟨f,hf,la,rb⟩ := OnSet.glue part lp lq
  have st := stableOn hf.1.1 (A:=A) (fun _ h=>h) lp.stable la
  exact ⟨f,hf,by rw [amountPart c hf st part,amountAgree G c la,amountAgree G c rb,pa,qb]⟩

theorem putAside (hb : PM G b) (sd : Stable D b) (sub : Inside W D)
    (sw : Stable W b) (h : Hit G (rest D W) b c L a) :
    Hit G D b c L (size G W+a) := by
  obtain ⟨P,v,inc,st,cost,localP,hit⟩ := h
  have dis : Divide (eitherPart W P) W P :=
    ⟨fun _=>Iff.rfl,fun i w p=>(inc i p).2 w⟩
  have all : Inside (eitherPart W P) D :=
    fun i u=>u.elim (sub i) (fun hp=>(inc i hp).1)
  have eq := amountPart c (onRestriction hb sd) sw (divideRest sub)
  refine ⟨_,_,all,eitherStable sw st,Nat.le_trans (eitherCount _ _ _) (Nat.add_le_add_left cost _),
    attainJoin dis ⟨b,onRestriction hb sw,rfl⟩ localP,?_⟩
  rw [removeBoth,eq,show amount G W c b+amount G (rest D W) c b-(amount G W c b+v)=
     amount G (rest D W) c b-v by omega]
  exact hit

theorem allAside (test : Samples G c L) (hb : PM G b) (sd : Stable D b) :
    Hit G D b c L (size G D) := by
  have e : Optimal G (rest D D) c b := by
    intro p _ po
    have eq : p=b := funext fun i=>po i (by simp [rest])
    rw [eq]; exact Nat.le_refl _
  exact hitMinimum hb sd (fun _ h=>h) sd (Nat.le_refl _)
    (fun _ _ _=>test.mesh _ _ (EquivalentOn.refl _ _)) ⟨.inl rfl⟩ e

theorem afterRemoving (hb : PM G b) (ad : Inside A D)
    (sub : Inside P D) (sp : Stable P b) (sep : Separate G D A) :
    Separate G (rest D P) (rest A P) := by
  intro q hq
  obtain ⟨p,hp,_,rb⟩ := OnSet.glue (divideRest sub) (onRestriction hb sp) hq
  have st : Stable (rest A P) p := by
    have inside : Stable (rest D P) p :=
      stableOn hp.1.1 (A:=rest D P) (fun _ h=>h) hq.stable rb
    have stp : Stable P p := by
      intro i
      have := inside i
      have := hp.stable i
      have := sub i
      have := sub (p i)
      unfold rest at *
      grind
    exact restStable (sep p hp) stp
  exact stableOn hq.1.1 (A:=rest A P) (fun i a=>⟨ad i a.1,a.2⟩) st
    (fun i h=>(rb i h).symm)


theorem productHit (test : Samples G c L) (hb : PM G b) (sd : Stable D b)
    (part : Divide D A B) (sep : Separate G D A)
    (left : Hit G A b c L a) (right : Hit G B b c L k) : Hit G D b c L (a+k) := by
  obtain ⟨W,u,inc,wst,wp,wa,wl⟩ := left
  obtain ⟨F,v,sub,fst,fp,fb,fl⟩ := right
  have dis : Divide (eitherPart W F) W F :=
    ⟨fun _=>Iff.rfl,fun i w f=>part.sep i (inc i w) (sub i f)⟩
  have all : Inside (eitherPart W F) D :=
    fun i h=>(part.eqv i).mpr (h.imp (inc i) (sub i))
  have restPart : Divide (rest D (eitherPart W F)) (rest A W) (rest B F) := by
    refine ⟨?_,fun i hi h=>part.sep i hi.1 h.1⟩
    intro i
    have := part.eqv i
    have := part.sep i
    have := inc i;have := sub i
    unfold rest eitherPart;grind
  have stable := eitherStable wst fst
  have sepR := afterRemoving hb part.left all stable sep
  have eq : rest A (eitherPart W F) = rest A W := by
    funext i;apply propext
    have := part.sep i;have := sub i
    unfold rest eitherPart; grind
  rw [eq] at sepR
  have val := amountPart c (onRestriction hb sd) (sep b (onRestriction hb sd)) part
  refine ⟨_,_,all,stable,Nat.le_trans (eitherCount _ _ _) (Nat.add_le_add wp fp),
    attainJoin dis wa fb,?_⟩
  rw [show amount G D c b-(u+v)=(amount G A c b-u)+(amount G B c b-v) by omega]
  exact test.product _ _ _ restPart sepR _ _ wl fl

def Search (G : Graph V) (c : Color V) (L : Table V) (h : Nat) (v : Int) :=
  ∃ W t, size G W ≤ h ∧ Attains G W c t ∧ L (remaining W) (v-t)

theorem Hit.givesSearch (hit : Hit G whole b c L h) : Search G c L h (weight G c b) := by
  obtain ⟨W,t,_,_,cost,real,step⟩ := hit
  have e : rest whole W=remaining W := (wholeSplit W).complement
  rw [e,allAmount] at step
  exact ⟨W,t,cost,real,step⟩

theorem Search.sound (test : Samples G c L) (search : Search G c L h i) :
    ∃ p, PM G p ∧ weight G c p=i := by
  obtain ⟨W,t,_,get,hit⟩ := search
  have right := (test.mesh _ _ (EquivalentOn.refl _ _)).sound _ hit
  obtain ⟨p,hp,e⟩ := attainJoin (wholeSplit W) get right
  rw [allAmount] at e
  exact ⟨p,⟨hp.1,fun i=>(hp.2 i trivial).1⟩,by omega⟩

theorem fastSearch (test : Samples G c L) (fast : Fast G whole o R (tolerance R)) (v : Int) :
    Search G c L (budget R) v ↔ ∃ p, PM G p ∧ weight G c p=v := by
  refine ⟨fun h=>h.sound test,?_⟩
  rintro ⟨p,hp,rfl⟩
  exact (test.direct hp (by intro; rfl) fast).givesSearch


end
end Robust
