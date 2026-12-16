import Separator.Pieces

/-! Minimal sets on which the restricted base matching can be augmented. -/
namespace Separator
open CliqueCompletion
noncomputable section
open Classical
variable {V : Type}

structure Segment (G : Graph V) (b : V → V) (x y : V) (S : V → Prop) : Prop where
  ne : x ≠ y
  left : S x
  right : S y
  ends : ∀ i, S i → (part b S i = i ↔ i = x ∨ i = y)
  fit : Feasible G S

def Minimal (G : Graph V) (b : V → V) (x y : V) (S : V → Prop) : Prop :=
  ∀ R, Segment G b x y R → (∀ i, R i → S i) → size G S ≤ size G R

theorem reduceSegment {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (good : Segment G b x y S) :
    ∃ R, Segment G b x y R ∧ Minimal G b x y R ∧ (∀ i, R i → S i) := by
  obtain ⟨n,⟨R,hR,sub,e⟩,lo⟩ := leastNat
    (fun n => ∃ R, Segment G b x y R ∧ (∀ i, R i → S i) ∧ size G R = n)
    (n:=size G S) ⟨S,good,fun _ h => h,rfl⟩
  refine ⟨R,hR,?_,sub⟩
  intro A hA asub
  rw [e]
  exact lo _ ⟨A,hA,fun i h => sub i (asub i h),rfl⟩

theorem Segment.interior {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (good : Segment G b x y S) {i : V} (hi : S i) (ix : i ≠ x) (iy : i ≠ y) :
    b i ≠ i ∧ S (b i) := by
  have h := good.ends i hi
  unfold part at h
  grind

theorem Segment.stop {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (good : Segment G b x y S) {i : V} (hi : i = x ∨ i = y) :
    b i = i ∨ ¬S (b i) := by
  have v : S i := by rcases hi with rfl | rfl; exact good.left; exact good.right
  have h := (good.ends i v).mpr hi
  unfold part at h
  grind

theorem restrictSegment {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (good : Segment G b x y S) {A : V → Prop} (sub : ∀ i, A i → S i)
    (ax : A x) (ay : A y) (closed : ∀ i, A i → A (part b S i))
    (possible : Feasible G A) : Segment G b x y A := by
  refine ⟨good.ne,ax,ay,?_,possible⟩
  intro i hi
  have h := good.ends i (sub i hi)
  have hc := closed i hi
  have eq : part b A i = part b S i := by
    have := sub i hi
    unfold part at *
    grind
  rwa [eq]

/-- The portion left after cutting an edge can expose any chosen member
together with an appropriate endpoint. -/
theorem twoEnds {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (hb : Legal G b) (sg : Segment G b x y S) (small : Minimal G b x y S)
    {z : V} (sz : S z) :
    ∃ u, (u = x ∨ u = y) ∧ u ≠ z ∧ Feasible G (fun i => S i ∧ i ≠ u ∧ i ≠ z) := by
  obtain ⟨p,hp,fit⟩ := sg.fit
  have n := sg.ne
  have invp := hp.1
  unfold CliqueCompletion.Inv at invp
  have ps := stable_of_fits hp.1 fit
  have fs := partStable b S
  have ff := partLegal hb S
  have defF (i : V) : part b S i = i ↔ ¬S i ∨ i=x ∨ i=y := by
    by_cases si : S i
    · simp [si,sg.ends i si]
    · simp [part,si]
  have ps0 := (fit z sz).1
  have ps1 := (fit z sz).2
  have defP (i : V) (si : S i) : cut p z i = i ↔ i=z ∨ i=p z := by
    have := (fit i si).1
    unfold cut
    grind
  have st : Stable S (cut p z) := by
    intro i
    have := ps i
    unfold cut
    grind
  have pickEnd (u : V) (hu : u=x ∨ u=y) (nz : u≠z)
      (g : V → V) (hg : Legal G g) (gs : Stable S g)
      (fix : ∀ i, S i → (g i = i ↔ i=z ∨ i=u)) :
      ∃ u, (u = x ∨ u = y) ∧ u ≠ z ∧ Feasible G (fun i => S i ∧ i ≠ u ∧ i ≠ z) := by
    refine ⟨u,hu,nz,g,hg,?_⟩
    intro i hi
    have := (gs i).mpr hi.1
    have := fix i hi.1
    have := fix (g i) (by grind)
    have := hg.1 i
    grind
  by_cases free : p z=x ∨ p z=y
  · exact pickEnd (p z) free ps0 _ (cutLegal hp z) st defP
  have fz : part b S (p z) ≠ p z := by have := defF (p z); grind
  obtain ⟨u,j,k,R,pu,ru,hu,uniq,hj,_,_,_,_,fj,_,rz,rs,ends,_,rt,rf,choose⟩ :=
    move (cutLegal hp z) ff b (p z) ((defP (p z) ps1).mpr (.inr rfl)) fz
      (fun i => ¬S i) (by grind) (fun i => not_congr (st i)) (fun i => not_congr (fs i))
  have su : S u := by grind
  have possibilities : u=x ∨ u=y ∨ u=z := by
    have := defF u
    have := defP u su
    grind
  by_cases e : u=z
  · have outside (i : V) (he : i=x ∨ i=y) : ¬R i := by
      intro r
      have h := ends i r (.inr ((defF i).mpr (.inr he)))
      have hh : i ≠ z := by
        -- A component closing at z is impossible if z itself is an endpoint.
        have hz := (defF u).mp
        have := defP u su
        grind
      grind
    have pc : ∀ i, S i ∧ ¬R i → S (p i) ∧ ¬R (p i) := by
      intro i hi
      have g := (ps i).mpr hi.1
      have h := rt i
      unfold cut at h
      grind
    let A := fun i => S i ∧ ¬R i
    have restricted : Segment G b x y A :=
      restrictSegment sg (fun _ h => h.1)
        ⟨sg.left, outside x (.inl rfl)⟩ ⟨sg.right,outside y (.inr rfl)⟩
        (fun i hi => ⟨(fs i).mpr hi.1, mt (rf i).mp hi.2⟩)
        ⟨p,hp, fun i h => ⟨(fit i h.1).1, pc i h⟩⟩
    have le := small A restricted (fun _ h => h.1)
    have lt := shrinkSize (G:=G) (A:=A) (fun _ h => h.1) sz (by unfold A; grind)
    omega
  have e' : u = x ∨ u = y := by grind
  have js : Stable S j := by
    -- Exchanging within S keeps it invariant. No exposure was outside S.
    intro i
    have := choose i
    have := fs i
    have := st i
    grind
  apply pickEnd u e' e j hj js
  intro i si
  specialize fj i
  have := defP i si
  have := defF i
  grind


theorem shortcut {G : Graph V} {p : V → V} {S K : V → Prop}
    (hp : Legal G p) (fit : Fits p S) (cl : Clique G K) {v w : V}
    (sv : S v) (sw : S w) (ne : v ≠ w) (kv : K (p v)) (kw : K (p w)) :
    Feasible G (fun i => S i ∧ i ≠ v ∧ i ≠ w) := by
  let R := fun i => S i ∧ i ≠ v ∧ i ≠ w
  have hp' := hp.1
  unfold CliqueCompletion.Inv at hp'
  by_cases h : p v = w
  · refine ⟨p,hp,?_⟩
    intro i hi
    have := fit i hi.1
    grind
  have pq : p v ≠ p w := by grind
  have pv := fit v sv
  have pw := fit w sw
  have f1 : part p R (p v) = p v := by simp [part,R,hp' v]
  have f2 : part p R (p w) = p w := by simp [part,R,hp' w]
  have good := joinLegal (partLegal hp R) pq f1 f2 (cl _ _ kv kw pq)
  refine ⟨_,good,?_⟩
  intro i hi
  have := fit i hi.1
  unfold join part R
  grind

theorem volume {G : Graph V} {b : V → V} {x y : V} {S K : V → Prop}
    (hb : Legal G b) (sg : Segment G b x y S) (small : Minimal G b x y S)
    (cl : Clique G K) :
    size G S ≤ 4 * size G (fun i => S i ∧ ¬K i) + 2 := by
  obtain ⟨p,hp,fit⟩ := sg.fit
  let O := fun i => S i ∧ ¬K i
  have invp := hp.1
  have invb := hb.1
  unfold CliqueCompletion.Inv at invb invp
  have geom (i : V) (hi : S i) (ix : i≠x) (iy : i≠y) :
      O i ∨ O (b i) ∨ O (p i) ∨ O (p (b i)) := by
    obtain ⟨ne,hi'⟩ := sg.interior hi ix iy
    have bx : b i ≠ x := by
      have := sg.stop (i:=x) (.inl rfl)
      grind
    have by' : b i ≠ y := by
      have := sg.stop (i:=y) (.inr rfl)
      grind
    have aa := (fit i hi).2
    have bb := (fit (b i) hi').2
    by_cases h : K (p i) ∧ K (p (b i))
    · let R := fun j => S j ∧ j ≠ i ∧ j ≠ b i
      have sub : ∀ j, R j → S j := fun _ h => h.1
      have covered := shortcut hp fit cl hi hi' (Ne.symm ne) h.1 h.2
      have seg : Segment G b x y R := by
        refine restrictSegment sg sub ⟨sg.left,Ne.symm ix,Ne.symm bx⟩
          ⟨sg.right,Ne.symm iy,Ne.symm by'⟩ ?_ covered
        intro j hj
        have := partStable b S j
        unfold R part at *
        grind
      have le := small R seg sub
      have lt := shrinkSize (G:=G) sub hi (by simp [R])
      omega
    · unfold O
      grind
  let A := fun i => O i ∨ O (b i)
  let B := fun i => O (p i) ∨ O (p (b i))
  have ca : size G A ≤ 2 * size G O := by
    have h := unionBound (G:=G) (C:=A) (A:=O) (B:=fun i=>O (b i)) (fun _ g => g)
    have := invSize G hb.1 O
    omega
  have cb : size G B ≤ 2 * size G O := by
    have h := unionBound (G:=G) (C:=B) (A:=fun i=>O (p i)) (B:=fun i=>O (p (b i)))
      (fun _ g => g)
    have := invSize G hp.1 O
    have := invSize G hb.1 (fun i => O (p i))
    omega
  have h := unionBound (G:=G) (C:=S) (A:=fun i=>i=x ∨ i=y) (B:=fun i=>A i ∨ B i)
    (by intro i hi; unfold A B; by_cases h : i=x ∨ i=y
        · exact .inl h
        · have := geom i hi (by grind) (by grind); grind)
  have hh := unionBound (G:=G) (C:=fun i=>A i ∨ B i) (A:=A) (B:=B) (fun _ g => g)
  have := countTwo (G:=G) sg.ne
  change size G S ≤ 4 * size G O + 2
  omega


theorem fitChange {G : Graph V} {U R : V → Prop} (h : Feasible G U)
    (eq : ∀ i, R i ↔ U i) : Feasible G R := by
  rw [show R=U from funext fun i => propext (eq i)]
  exact h

theorem addPair {G : Graph V} {U R : V → Prop} (h : Feasible G U)
    {x y : V} (e : G.edge x y) (nx : ¬U x) (ny : ¬U y) (ne : x≠y)
    (eq : ∀ i, R i ↔ U i ∨ i=x ∨ i=y) : Feasible G R := by
  obtain ⟨p,hp,fit⟩ := h
  have legal := joinLegal (partLegal hp U) ne
    (part_outside _ _ _ nx) (part_outside _ _ _ ny) e
  refine ⟨_,legal,?_⟩
  intro i hi
  rcases (eq i).mp hi with h|h|h
  · obtain ⟨g,k⟩ := fit i h
    have eq' : join (part p U) x y i = p i := by unfold join part; grind
    rw [eq']
    exact ⟨g, by grind⟩
  · subst i
    simp only [join]
    grind
  · subst i
    simp only [join]
    grind

def extended (b : V → V) (S : V → Prop) (x y i : V) := S i ∨ i=b x ∨ i=b y

theorem pass {G : Graph V} {b : V → V} {x y : V} {S : V → Prop}
    (hb : Legal G b) (sg : Segment G b x y S) (small : Minimal G b x y S)
    (out1 : ¬S (b x)) (out2 : ¬S (b y))
    {z : V} (sz : extended b S x y z) :
    ∃ v, (v = b x ∨ v = b y) ∧ v ≠ z ∧
          Feasible G (fun i => extended b S x y i ∧ i≠v ∧ i≠z) := by
  have h := hb.1
  unfold CliqueCompletion.Inv at h
  have xn := sg.left
  have yn := sg.right
  have ne := sg.ne
  unfold extended at *
  rcases sz with sz|sz|sz
  · obtain ⟨u,ends,uz,ok⟩ := twoEnds hb sg small sz
    rcases ends with e|e
    · subst u
      refine ⟨b y,.inr rfl,by grind,?_⟩
      apply addPair ok ((hb.2 x).resolve_left (by grind)) (by grind) (by grind) (by grind)
      grind
    · subst u
      refine ⟨b x,.inl rfl,by grind,?_⟩
      apply addPair ok ((hb.2 y).resolve_left (by grind)) (by grind) (by grind) (by grind)
      grind
  · exact ⟨b y,.inr rfl,by grind,fitChange sg.fit (by grind)⟩
  · exact ⟨b x,.inl rfl,by grind,fitChange sg.fit (by grind)⟩

end
end Separator
