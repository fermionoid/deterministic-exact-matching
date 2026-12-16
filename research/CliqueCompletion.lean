import Init

/-!
# Completing a connected set reached from two exposed vertices

Research draft · Awaiting independent review.
Finite matchings are involutions with exposed vertices as fixed points.
Costs count incidences, twice the number of edges outside a base matching.
The final statement concerns minimum costs of matchings directly.
-/

namespace CliqueCompletion

variable {V : Type} [DecidableEq V]

def Inv (p : V → V) : Prop := ∀ x, p (p x) = x

def Stop (p : V → V) (l : List V) (x : V) : Prop :=
  p x = x ∨ p x ∉ l

def Closed (p : V → V) (l : List V) (s : V → Prop) : Prop :=
  ∀ u, s u → p u ∈ l → s (p u)

/-- Follow the open alternating path from x. The recursion erases just one
vertex each time and interchanges the roles of the two matchings. -/
theorem trace (l : List V) (nodup : l.Nodup) (p q : V → V) (hp : Inv p) (hq : Inv q)
    (x : V) (hx : x ∈ l) (px : Stop p l x) (qx : ¬ Stop q l x) :
    ∃ (s : V → Prop) (z : V),
      x ≠ z ∧ s x ∧ s z ∧ (∀ i, s i → i ∈ l) ∧
      Closed p l s ∧ Closed q l s ∧
      (∀ i, s i → ((Stop p l i ∨ Stop q l i) ↔ (i = x ∨ i = z))) ∧
      (∀ i, s i → ¬ (Stop p l i ∧ Stop q l i)) := by
  let y := q x
  have xy : x ≠ y := fun h => qx (Or.inl h.symm)
  have hy : y ∈ l := by
    by_cases h : y ∈ l
    · exact h
    · exact False.elim (qx (Or.inr h))
  have qy : q y = x := hq x
  have ny : ¬ Stop q l y := by unfold Stop; grind
  have closedStop (u : V) (h : Stop p l u) (g : p u ∈ l) : p u = u :=
    h.resolve_right (fun hz => hz g)
  by_cases py : Stop p l y
  · refine ⟨fun i => i = x ∨ i = y, y, xy, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
    · grind
    · intro u hu g
      rcases hu with rfl | rfl
      · exact Or.inl (closedStop _ px g)
      · exact Or.inr (closedStop _ py g)
    · intro u hu _
      change q u = x ∨ q u = y
      change u = x ∨ u = y at hu
      grind
    · intro u hu
      exact ⟨fun _ => hu, fun h => Or.inl (by grind)⟩
    · intro u hu
      change u = x ∨ u = y at hu
      grind
  let a := l.erase x
  have nx : x ∉ a := nodup.not_mem_erase
  have sub (u : V) (g : u ∈ a) : u ∈ l := List.erase_subset g
  have inside (u : V) (h : u ∈ l) (ne : u ≠ x) : u ∈ a :=
    (List.mem_erase_of_ne ne).mpr h
  have same (u : V) (h : u ∈ a) : Stop p a u ↔ Stop p l u := by
    have ne : p u ≠ x := by
      intro e
      have pu : p x = u := e ▸ hp u
      have hu := sub u h
      unfold Stop at px
      grind
    unfold Stop
    have := inside (p u)
    have := sub (p u)
    grind
  have rem (u : V) : Stop q a u ↔ Stop q l u ∨ u = y := by
    have qu : q u = x ↔ u = y := ⟨fun h => by rw [← hq u, h], fun h => h ▸ qy⟩
    unfold Stop
    have := inside (q u)
    have := sub (q u)
    grind
  have ya := inside y hy (Ne.symm xy)
  obtain ⟨s,z,yz,sy,sz,sa,cs,ds,ends,uniq⟩ :=
    trace a (nodup.erase x) q p hq hp y ya ((rem y).mpr (Or.inr rfl))
      (fun h => py ((same y ya).mp h))
  have xz : x ≠ z := by have := sa z sz; grind
  refine ⟨fun i => i = x ∨ s i, z, xz, Or.inl rfl, Or.inr sz, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl|hi)
    · exact hx
    · exact sub i (sa i hi)
  · rintro i (rfl|hi) g
    · exact Or.inl (closedStop _ px g)
    · by_cases h : p i = x
      · exact Or.inl h
      · exact Or.inr (ds i hi (inside _ g h))
  · rintro i (rfl|hi) g
    · exact Or.inr sy
    · by_cases h : q i = x
      · exact Or.inl h
      · exact Or.inr (cs i hi (inside _ g h))
  · rintro i (rfl|hi)
    · exact iff_of_true (Or.inl px) (Or.inl rfl)
    · have ih := ends i hi
      rw [rem, same i (sa i hi)] at ih
      have := sa i hi
      grind
  · rintro i (rfl|hi)
    · exact fun h => qx h.2
    · have ih := uniq i hi
      rw [rem, same i (sa i hi)] at ih
      grind
termination_by l.length
decreasing_by
  rw [List.length_erase_of_mem hx]
  have : 0 < l.length := List.length_pos_of_mem hx
  omega

structure Graph (V : Type) where
  vs : List V
  unique : vs.Nodup
  full : ∀ v, v ∈ vs
  edge : V → V → Prop
  sym : ∀ {u v}, edge u v → edge v u

def Legal (G : Graph V) (p : V → V) : Prop :=
  Inv p ∧ ∀ i, p i = i ∨ G.edge i (p i)

def Pair (p : V → V) (x y : V) : Prop :=
  x ≠ y ∧ ∀ i, p i = i ↔ i = x ∨ i = y

def Full (p : V → V) : Prop := ∀ i, p i ≠ i

def charge (b p : V → V) (i : V) : Nat :=
  if p i = i ∨ p i = b i then 0 else 1

def costOn (l : List V) (b p : V → V) : Nat :=
  (l.map (charge b p)).sum

def cost (G : Graph V) (b p : V → V) : Nat := costOn G.vs b p

theorem base_zero (G : Graph V) (b : V → V) : cost G b b = 0 := by
  unfold cost costOn
  generalize G.vs = l
  induction l <;> simp_all [charge]

def Stable (s : V → Prop) (p : V → V) : Prop := ∀ i, s (p i) ↔ s i

noncomputable def pick (s : V → Prop) (p q : V → V) (i : V) : V := by
  classical
  exact if s i then q i else p i

omit [DecidableEq V] in
theorem pick_yes {s : V → Prop} {i : V} (h : s i) (p q : V → V) :
    pick s p q i = q i := by simp [pick, h]

omit [DecidableEq V] in
theorem pick_no {s : V → Prop} {i : V} (h : ¬s i) (p q : V → V) :
    pick s p q i = p i := by simp [pick, h]

omit [DecidableEq V] in
theorem pick_ok {G : Graph V} {p q : V → V} {s : V → Prop}
    (hp : Legal G p) (hq : Legal G q) (sp : Stable s p) (sq : Stable s q) :
    Legal G (pick s p q) ∧ Stable s (pick s p q) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u
    by_cases h : s u
    · rw [pick_yes h, pick_yes ((sq u).mpr h), hq.1]
    · rw [pick_no h, pick_no (mt (sp u).mp h), hp.1]
  · intro u
    by_cases h : s u
    · rw [pick_yes h]
      exact hq.2 u
    · rw [pick_no h]
      exact hp.2 u
  · intro u
    by_cases h : s u
    · rw [pick_yes h, sq]
    · rw [pick_no h, sp]

theorem pick_cost (G : Graph V) (b p q : V → V) (s : V → Prop) :
    cost G b (pick s p q) + cost G b (pick s q p) = cost G b p + cost G b q := by
  unfold cost costOn
  generalize G.vs = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    by_cases h : s i
    · simp only [charge, pick_yes h]
      omega
    · simp only [charge, pick_no h]
      omega

/-- The matching exchange identity, optionally with an invariant part to avoid. -/
theorem move {G : Graph V} {p q : V → V} (hp : Legal G p) (hq : Legal G q)
    (b : V → V) (x : V) (px : p x = x) (qx : q x ≠ x)
    (A : V → Prop) (ax : ¬A x) (ap : Stable A p) (aq : Stable A q) :
    ∃ (z : V) (u v : V → V) (s : V → Prop),
      x ≠ z ∧ ¬A z ∧ (p z = z ∨ q z = z) ∧ ¬(p z = z ∧ q z = z) ∧
      Legal G u ∧ Legal G v ∧ cost G b u + cost G b v = cost G b p + cost G b q ∧
      Stable s u ∧ Stable s v ∧
      (∀ i, (u i = i ↔ ((i = x ∨ i = z) ∧ q i = i) ∨ (i ≠ x ∧ i ≠ z ∧ p i = i))) ∧
      (∀ i, (v i = i ↔ ((i = x ∨ i = z) ∧ p i = i) ∨ (i ≠ x ∧ i ≠ z ∧ q i = i))) ∧
      s x ∧ s z ∧ (∀ i, s i → (p i = i ∨ q i = i) → i = x ∨ i = z) ∧
      (∀ i, ¬s i → v i = q i) ∧ Stable s p ∧ Stable s q ∧
      (∀ i, u i = p i ∨ u i = q i) := by
  classical
  let l := G.vs.filter (fun i => decide (¬A i))
  have mem (i : V) : i ∈ l ↔ ¬A i := by simp [l, G.full]
  have pop (i : V) (hi : i ∈ l) : p i ∈ l := (mem _).mpr (mt (ap i).mp ((mem _).mp hi))
  have qop (i : V) (hi : i ∈ l) : q i ∈ l := (mem _).mpr (mt (aq i).mp ((mem _).mp hi))
  have ps (i : V) (hi : i ∈ l) : Stop p l i ↔ p i = i := by simp [Stop, pop i hi]
  have qs (i : V) (hi : i ∈ l) : Stop q l i ↔ q i = i := by simp [Stop, qop i hi]
  have xl := (mem x).mpr ax
  obtain ⟨s,z,hxz,sx,sz,hs,cp,cq,ends,honly⟩ :=
    trace l (G.unique.filter _) p q hp.1 hq.1 x xl ((ps x xl).mpr px) (mt (qs x xl).mp qx)
  have sp : Stable s p := by
    have fw (i : V) (h : s i) := cp i h (pop i (hs i h))
    intro i
    exact ⟨fun h => hp.1 i ▸ fw (p i) h, fw i⟩
  have sq : Stable s q := by
    have fw (i : V) (h : s i) := cq i h (qop i (hs i h))
    intro i
    exact ⟨fun h => hq.1 i ▸ fw (q i) h, fw i⟩
  have final (i : V) (hi : s i) : (p i = i ∨ q i = i) ↔ i = x ∨ i = z := by
    rw [← ps i (hs i hi), ← qs i (hs i hi)]
    exact ends i hi
  have uniq := honly z sz
  rw [ps z (hs z sz), qs z (hs z sz)] at uniq
  obtain ⟨h₁,s₁⟩ := pick_ok hp hq sp sq
  obtain ⟨h₂,s₂⟩ := pick_ok hq hp sq sp
  refine ⟨z,_,_,s,hxz,(mem z).mp (hs z sz),(final z sz).mpr (.inr rfl),uniq,
    h₁,h₂,pick_cost G b p q s,s₁,s₂,?_,?_,sx,sz,(fun i h => (final i h).mp),(fun _ h => pick_no h q p),sp,sq,?_⟩
  · intro i
    by_cases h : s i
    · rw [pick_yes h]
      have := final i h
      grind
    · rw [pick_no h]
      grind
  · intro i
    by_cases h : s i
    · rw [pick_yes h]
      have := final i h
      grind
    · rw [pick_no h]
      grind

  · intro i
    by_cases h : s i
    · exact .inr (pick_yes h _ _)
    · exact .inl (pick_no h _ _)

theorem eraseCost (l : List V) (b p : V → V) (x : V) (hx : x ∈ l) :
    costOn l b p = charge b p x + costOn (l.erase x) b p := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases e : a = x
    · subst a
      simp [costOn]
    · have mem : x ∈ l := by simpa [Ne.symm e] using hx
      have := ih mem
      unfold costOn at *
      simp only [List.erase_cons_tail (by simp [e] : ¬(a == x) = true),
        List.map_cons, List.sum_cons]
      omega

theorem sameCost (l : List V) (b p q : V → V)
    (h : ∀ i, i ∈ l → p i = q i) : costOn l b p = costOn l b q := by
  unfold costOn
  rw [List.map_congr_left (g := charge b q) (f := charge b p)]
  · intro i hi
    simp [charge, h i hi]

theorem addEdge {G : Graph V} {p : V → V} (hp : Legal G p)
    (b : V → V) {x y : V} (holes : Pair p x y) (e : G.edge x y) :
    ∃ q, Legal G q ∧ Full q ∧ cost G b q ≤ cost G b p + 2 := by
  let q : V → V := fun i => if i = x then y else if i = y then x else p i
  obtain ⟨xy,h⟩ := holes
  have agree (i : V) (ix : i ≠ x) (iy : i ≠ y) : q i = p i := by simp [q,ix,iy]
  have fqx : q x = y := by simp [q]
  have fqy : q y = x := by simp [q,Ne.symm xy]
  have inv := hp.1
  unfold Inv at inv
  refine ⟨q, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i
    by_cases ix : i = x
    · rw [ix, fqx, fqy]
    by_cases iy : i = y
    · rw [iy, fqy, fqx]
    rw [agree i ix iy, agree (p i) (by grind) (by grind), inv]
  · intro i
    have := hp.2 i
    have := G.sym e
    grind
  · unfold Full
    grind
  · have mem : y ∈ G.vs.erase x := (List.mem_erase_of_ne (Ne.symm xy)).mpr (G.full y)
    have n : (G.vs.erase x).Nodup := G.unique.erase x
    have c : costOn ((G.vs.erase x).erase y) b q = costOn ((G.vs.erase x).erase y) b p := by
      apply sameCost
      intro i hi
      exact agree i (fun e => G.unique.not_mem_erase (e ▸ List.erase_subset hi))
        (fun e => n.not_mem_erase (e ▸ hi))
    unfold cost
    rw [eraseCost _ b q x (G.full x), eraseCost _ b q y mem, c,
        eraseCost _ b p x (G.full x), eraseCost _ b p y mem]
    have small (v : V) : charge b q v ≤ 1 := by unfold charge; split <;> omega
    have := small x
    have := small y
    omega

def Exposes (G : Graph V) (r s : V) (i : V) (p : V → V) : Prop :=
  Legal G p ∧ ∃ z, (z = r ∨ z = s) ∧ Pair p i z

def PriceAt (G : Graph V) (b : V → V) (r s x : V) (t : Nat) : Prop :=
  (∃ p, Exposes G r s x p ∧ cost G b p = t) ∧
  (∀ p, Exposes G r s x p → t ≤ cost G b p)

def Bound (G : Graph V) (b : V → V) (L T : Nat) (d : V → Nat) (x y : V) : Prop :=
  ∀ p, Legal G p → Pair p x y → L + d x + d y ≤ cost G b p + 2 + 2*T

omit [DecidableEq V] in
theorem revPair {p : V → V} {x y : V} (h : Pair p x y) : Pair p y x := by
  unfold Pair at *
  grind

theorem rootZero {G : Graph V} {b : V → V} {r s : V}
    (hb : Legal G b) (bb : Pair b r s) {x : V} {t : Nat}
    (dx : PriceAt G b r s x t) (hx : x = r ∨ x = s) : t = 0 := by
  have ex : Exposes G r s x b := by
    rcases hx with rfl|rfl
    · exact ⟨hb, _, .inr rfl, bb⟩
    · exact ⟨hb, _, .inl rfl, revPair bb⟩
  have := dx.2 b ex
  rw [base_zero] at this
  omega

theorem four {G : Graph V} {b p : V → V} {r s x y z : V}
    (hb : Legal G b) (bb : Pair b r s) (hp : Legal G p)
    {d : V → Nat} (dx : PriceAt G b r s x (d x)) (dy : PriceAt G b r s y (d y))
    (dz : PriceAt G b r s z (d z)) (a : V) (ha : a = r ∨ a = s)
    (holes : ∀ i, p i = i ↔ i = x ∨ i = y ∨ i = z ∨ i = a) :
    d x ≤ cost G b p ∨ d y ≤ cost G b p ∨ d z ≤ cost G b p := by
  by_cases hx : x = r ∨ x = s
  · have := rootZero hb bb dx hx
    omega
  by_cases hy : y = r ∨ y = s
  · have := rootZero hb bb dy hy
    omega
  by_cases hz : z = r ∨ z = s
  · have := rootZero hb bb dz hz
    omega
  obtain ⟨rs,hfix⟩ := bb
  obtain ⟨w,hw,wa⟩ : ∃ w, (w = r ∨ w = s) ∧ w ≠ a := by
    rcases ha with h|h
    · exact ⟨s, .inr rfl, by grind⟩
    · exact ⟨r, .inl rfl, by grind⟩
  obtain ⟨k,u,v,_,_,_,hk,hk',hu,_,c,_,_,fu,_⟩ :=
    move hb hp b w ((hfix w).mpr hw) (by grind) (fun _ => False)
      (fun h => h) (by intro; rfl) (by intro; rfl)
  have abc : k = x ∨ k = y ∨ k = z := by grind
  have diff : k ≠ a := by grind
  have ku : Pair u k a := ⟨diff, by intro i; specialize fu i; grind⟩
  have ex : Exposes G r s k u := ⟨hu, a, ha, ku⟩
  rw [base_zero] at c
  have small : cost G b u ≤ cost G b p := by omega
  rcases abc with rfl|rfl|rfl
  · exact .inl (Nat.le_trans (dx.2 u ex) small)
  · exact .inr (.inl (Nat.le_trans (dy.2 u ex) small))
  · exact .inr (.inr (Nat.le_trans (dz.2 u ex) small))

theorem alongEdge {G : Graph V} {b : V → V} {T L : Nat}
    (lower : ∀ f, Legal G f → Full f → L ≤ cost G b f)
    {x y : V} {d : V → Nat} (hx : d x ≤ T) (hy : d y ≤ T)
    (e : G.edge x y) : Bound G b L T d x y := by
  intro p hp holes
  obtain ⟨q,hq,perfect,c⟩ := addEdge hp b holes e
  have := lower q hq perfect
  omega

/-- The two-endpoint lower bound passes through a third reached vertex.
No error accumulates with the length of a chain. -/
theorem trans {G : Graph V} {b : V → V} {r s x y z : V}
    {T L : Nat} {d : V → Nat}
    (hb : Legal G b) (bb : Pair b r s)
    (lower : ∀ f, Legal G f → Full f → L ≤ cost G b f)
    (dx : PriceAt G b r s x (d x)) (dy : PriceAt G b r s y (d y))
    (dz : PriceAt G b r s z (d z))
    (hx : d x ≤ T) (hy : d y ≤ T) (hz : d z ≤ T)
    (xy : Bound G b L T d x y) (yz : Bound G b L T d y z) :
    Bound G b L T d x z := by
  by_cases e : x = y
  · exact e.symm ▸ yz
  by_cases f : y = z
  · exact f ▸ xy
  intro p hp pxz
  obtain ⟨q,⟨hq,a,ha,qya⟩,cy⟩ := dy.1
  by_cases ex : x = a
  · have r0 := rootZero hb bb dx (by grind)
    have g := xy q hq (by rw [ex]; exact revPair qya)
    have le := dz.2 p ⟨hp, a, ha, ex ▸ revPair pxz⟩
    omega
  by_cases ez : z = a
  · have r0 := rootZero hb bb dz (by grind)
    have g := yz q hq (by rw [ez]; exact qya)
    have le := dx.2 p ⟨hp, a, ha, ez ▸ pxz⟩
    omega
  obtain ⟨xz,fp⟩ := pxz
  obtain ⟨ya,fq⟩ := qya
  obtain ⟨k,u,v,_,xk,_,hk,_,hu,hv,c,_,_,fu,fv,_⟩ :=
    move hp hq b x ((fp x).mpr (.inl rfl)) (by grind)
      (fun _ => False) (fun h => h) (by intro; rfl) (by intro; rfl)
  have alt : k = z ∨ k = y ∨ k = a := by grind
  rcases alt with h|h|h
  · have l0 := lower u hu (by intro i; specialize fu i; grind)
    have l1 := four hb bb hv dx dy dz a ha (by intro i; specialize fv i; grind)
    omega
  · have pa : Pair u z y := ⟨Ne.symm f, by intro i; specialize fu i; grind⟩
    have pb : Pair v x a := ⟨ex, by intro i; specialize fv i; grind⟩
    have l0 := yz u hu (revPair pa)
    have l1 := dx.2 v ⟨hv, a, ha, pb⟩
    omega
  · have pa : Pair u z a := ⟨ez, by intro i; specialize fu i; grind⟩
    have pb : Pair v x y := ⟨e, by intro i; specialize fv i; grind⟩
    have l0 := xy v hv pb
    have l1 := dz.2 u ⟨hu, a, ha, pa⟩
    omega

/-- A matching exposing only vertices of C can be reduced to at most
two such holes, with no greater cost. -/
theorem compress {G : Graph V} {b p : V → V} {r s : V} {C : V → Prop}
    (hb : Legal G b) (bb : Pair b r s) (hp : Legal G p)
    (inside : ∀ i, p i = i → C i) :
    ∃ z, Legal G z ∧ cost G b z ≤ cost G b p ∧
      (Full z ∨ ∃ x y, C x ∧ C y ∧ Pair z x y) := by
  obtain ⟨rs,ends⟩ := bb
  by_cases hr : p r = r
  · by_cases hs : p s = s
    · exact ⟨b, hb, by rw [base_zero]; omega,
        .inr ⟨r,s,inside r hr,inside s hs,rs,ends⟩⟩
    obtain ⟨y,u,v,_,sy,_,hy,uniq,hu,_,cost1,_,_,fu,_⟩ :=
      move hb hp b s ((ends s).mpr (.inr rfl)) hs (fun _ => False)
        id (by intro; rfl) (by intro; rfl)
    have cy := inside y (by grind)
    rw [base_zero] at cost1
    refine ⟨u,hu,by omega,.inr ⟨r,y,inside r hr,cy,?_,?_⟩⟩
    · grind
    · intro i; specialize fu i; grind
  obtain ⟨y,u,v,S,ry,_,hy,uniq,hu,hv,c,su,sv,fu,fv,sr,sy,et,_⟩ :=
    move hb hp b r ((ends r).mpr (.inl rfl)) hr (fun _ => False)
      id (by intro; rfl) (by intro; rfl)
  rw [base_zero] at c
  by_cases e : y = s
  · refine ⟨u,hu,by omega,.inl ?_⟩
    intro i; specialize fu i; grind
  have cy := inside y (by grind)
  by_cases hs : p s = s
  · refine ⟨u,hu,by omega,.inr ⟨y,s,cy,inside s hs,e,?_⟩⟩
    intro i; specialize fu i; grind
  have us : u s = s := by specialize fu s; grind
  have vs : v s ≠ s := by specialize fv s; grind
  have outside : ¬S s := by
    intro h
    have := et s h (.inl ((ends s).mpr (.inr rfl)))
    grind
  obtain ⟨a,w,j,_,sa,out,ha,_,hw,_,c2,_,_,fw,_⟩ :=
    move hu hv b s us vs S outside su sv
  have ca := inside a (by specialize fu a; specialize fv a; grind)
  refine ⟨w,hw,by omega,.inr ⟨y,a,cy,ca,?_,?_⟩⟩
  · grind
  · intro i
    specialize fw i
    specialize fu i
    specialize fv i
    grind

noncomputable def strip (G : Graph V) (p : V → V) (i : V) : V := by
  classical
  exact if G.edge i (p i) then p i else i

omit [DecidableEq V] in
theorem strip_legal (G : Graph V) {p : V → V} (h : Inv p) :
    Legal G (strip G p) := by
  refine ⟨?_,?_⟩
  · intro i
    by_cases e : G.edge i (p i)
    · have a : strip G p i = p i := by simp [strip,e]
      rw [a]
      simp [strip, h i, G.sym e]
    · have a : strip G p i = i := by simp [strip,e]
      rw [a,a]
  · intro i
    unfold strip
    split <;> simp_all

theorem strip_bound (G : Graph V) (p b : V → V) (l : List V) :
    costOn l b (strip G p) ≤ costOn l b p := by
  unfold costOn
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Nat.add_le_add _ ih
    by_cases e : G.edge i (p i)
    · simp [charge,strip,e]
    · simp [charge,strip,e]

theorem strip_saves {G : Graph V} {b p : V → V} (hb : Legal G b)
    (inv : Inv p) (full : Full p) {x : V} (lost : ¬G.edge x (p x)) :
    cost G b (strip G p) + 2 ≤ cost G b p := by
  have saved (i : V) (bad : ¬G.edge i (p i)) :
      charge b (strip G p) i = 0 ∧ charge b p i = 1 := by
    have := hb.2 i
    have := full i
    have ne : p i ≠ b i := by grind
    simp [charge,strip,bad,ne,full i]
  obtain ⟨lx,rx⟩ := saved x lost
  have other : ¬G.edge (p x) (p (p x)) := by
    rw [inv x]
    exact fun h => lost (G.sym h)
  obtain ⟨ly,ry⟩ := saved (p x) other
  have mem : p x ∈ G.vs.erase x := (List.mem_erase_of_ne (full x)).mpr (G.full _)
  unfold cost
  rw [eraseCost _ b (strip G p) x (G.full x), eraseCost _ _ (strip G p) (p x) mem,
      eraseCost _ b p x (G.full x), eraseCost _ _ p (p x) mem]
  have := strip_bound G p b ((G.vs.erase x).erase (p x))
  omega

theorem leastNat (A : Nat → Prop) {n : Nat} (hn : A n) :
    ∃ k, A k ∧ ∀ j, A j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, A i ∧ i < n
    · obtain ⟨i,ok,lt⟩ := h
      exact ih i lt ok
    · exact ⟨n,hn,fun i hi => Nat.le_of_not_lt (fun lt => h ⟨i,hi,lt⟩)⟩

theorem prices {G : Graph V} {b : V → V} {r s : V} {T : Nat} {C : V → Prop}
    (reach : ∀ x, C x → ∃ p, Exposes G r s x p ∧ cost G b p ≤ T) :
    ∃ d : V → Nat, ∀ i, C i → PriceAt G b r s i (d i) ∧ d i ≤ T := by
  have h (i : V) : ∃ u, C i → PriceAt G b r s i u ∧ u ≤ T := by
    by_cases hi : C i
    · obtain ⟨p,pe,pc⟩ := reach i hi
      obtain ⟨k,hk,low⟩ :=
        leastNat (fun j => ∃ q, Exposes G r s i q ∧ cost G b q = j)
           (n := cost G b p) ⟨p,pe,rfl⟩
      refine ⟨k, fun _ => ⟨⟨hk,?_⟩, Nat.le_trans (low _ ⟨p,pe,rfl⟩) pc⟩⟩
      intro q qh
      exact low _ ⟨q,qh,rfl⟩
    · exact ⟨0, fun g => (hi g).elim⟩
  exact ⟨fun i => Classical.choose (h i), fun i => Classical.choose_spec (h i)⟩

inductive Walk (G : Graph V) (C : V → Prop) (x : V) : V → Prop where
  | refl : C x → Walk G C x x
  | step {u v} : Walk G C x u → G.edge u v → C v → Walk G C x v

def enlarged (G : Graph V) (C : V → Prop) : Graph V where
  vs := G.vs
  unique := G.unique
  full := G.full
  edge x y := G.edge x y ∨ (C x ∧ C y ∧ x ≠ y)
  sym := by
    rintro u v (h|⟨hu,hv,ne⟩)
    · exact .inl (G.sym h)
    · exact .inr ⟨hv,hu,Ne.symm ne⟩

/-- If all old perfect matchings need at least L edges outside b, and
every vertex of C can be exposed at cost at most t from one of the two
roots, every perfect matching in the completion of C needs at least
L - 2t such edges. The displayed inequality uses twice each edge count. -/
theorem clique {G : Graph V} {b : V → V} {r s : V} {C : V → Prop}
    {L t : Nat} (hb : Legal G b) (bb : Pair b r s)
    (lower : ∀ f, Legal G f → Full f → 2*L ≤ cost G b f)
    (connect : ∀ x y, C x → C y → Walk G C x y)
    (reach : ∀ x, C x → ∃ p, Exposes G r s x p ∧ cost G b p ≤ 2*t)
    (p : V → V) (hp : Legal (enlarged G C) p) (full : Full p) :
    2*L ≤ cost G b p + 4*t := by
  obtain ⟨d,pr⟩ := prices reach
  have bound (x y : V) (cx : C x) (cy : C y) : Bound G b (2*L) (2*t) d x y := by
    have go (v : V) (path : Walk G C x v) :
        C v ∧ Bound G b (2*L) (2*t) d x v := by
      induction path with
      | refl a => exact ⟨a, fun _ _ h => (h.1 rfl).elim⟩
      | @step u v _ edge hv ih =>
        obtain ⟨cu,prev⟩ := ih
        obtain ⟨px,dx⟩ := pr x cx
        obtain ⟨pu,du⟩ := pr u cu
        obtain ⟨pv,dv⟩ := pr v hv
        exact ⟨hv,trans hb bb lower px pu pv dx du dv prev (alongEdge lower du dv edge)⟩
    exact (go y (connect x y cx cy)).2
  by_cases old : ∀ x, G.edge x (p x)
  · have := lower p ⟨hp.1, fun i => .inr (old i)⟩ full
    omega
  obtain ⟨x,lost⟩ := Classical.byContradiction
    (fun h : ¬∃ i, ¬G.edge i (p i) => old (fun i =>
      Classical.byContradiction (fun g => h ⟨i,g⟩)))
  have save := strip_saves hb hp.1 full lost
  have inside (i : V) (hi : strip G p i = i) : C i := by
    by_cases h : G.edge i (p i)
    · simp [strip,h,full i] at hi
    · have e := (hp.2 i).resolve_left (full i)
      exact (Or.resolve_left e h).1
  obtain ⟨q,hq,c,a⟩ := compress hb bb (strip_legal G hp.1) inside
  rcases a with done|⟨u,v,cu,cv,holes⟩
  · have := lower q hq done
    omega
  · have := bound u v cu cv q hq holes
    omega

#print axioms trace
#print axioms move
#print axioms four
#print axioms trans
#print axioms compress
#print axioms clique

end CliqueCompletion
